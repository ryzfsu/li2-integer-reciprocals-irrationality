/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G039.Coordinates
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
def q11EdgeS004G039082P01U : Rat := ((4507701581947060435343 : Rat) / 3586821054937051722500)
def q11EdgeS004G039082P01LogArgument : Rat := ((34567869287376513550198927222758072683527649 : Rat) / 12865285280139744610777996960640217006250000)
def q11EdgeS004G039082P01AtanArgument : Rat := ((4507701581947060435343 : Rat) / 3774717967675000000000)
theorem q11EdgeS004G039082P01U_exact : q11EdgeS004G039082X - pinnedEdge 1 = q11EdgeS004G039082P01U := by
  have hBridge1 : q11EdgeS004G039082X = N3.frac (11705518955096909662561) (7173642109874103445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (7173642109874103445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11705518955096909662561 : Int) * 32 - (12 : Int) * 7173642109874103445000) * (3586821054937051722500 : Int) = (4507701581947060435343 : Int) * 7173642109874103445000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G039082X - pinnedEdge 1) = N3.frac (4507701581947060435343) (3586821054937051722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G039082P01U = N3.frac (4507701581947060435343) (3586821054937051722500) := rfl
  have hInt9 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4507701581947060435343 : Int) * 3586821054937051722500 = (4507701581947060435343 : Int) * 3586821054937051722500 := rfl
  have hBridge12 : (q11EdgeS004G039082X - pinnedEdge 1) = q11EdgeS004G039082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G039082P01LogArgument_exact : q11EdgeS004G039082P01U ^ 2 + q11EdgeS004G039082Y ^ 2 = q11EdgeS004G039082P01LogArgument := by
  have hBridge1 : q11EdgeS004G039082P01U = N3.frac (4507701581947060435343) (3586821054937051722500) := rfl
  have hInt2 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4507701581947060435343 : Int) * (4507701581947060435343 : Int) * (12865285280139744610777996960640217006250000 : Int) = (20319373551888031205293302222758072683527649 : Int) * 3586821054937051722500 * 3586821054937051722500 := rfl
  have hBridge6 : (q11EdgeS004G039082P01U * q11EdgeS004G039082P01U) = N3.frac (20319373551888031205293302222758072683527649) (12865285280139744610777996960640217006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01U ^ 2) = (q11EdgeS004G039082P01U * q11EdgeS004G039082P01U) := pow_two q11EdgeS004G039082P01U
  have hBridge8 : (q11EdgeS004G039082P01U ^ 2) = N3.frac (20319373551888031205293302222758072683527649) (12865285280139744610777996960640217006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt10 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1509887187070000000 : Int) * (1509887187070000000 : Int) * (2058445644822359137724479513702434721 : Int) = (2279759317678157175184900000000000000 : Int) * 1434728421974820689 * 1434728421974820689 := rfl
  have hBridge14 : (q11EdgeS004G039082Y * q11EdgeS004G039082Y) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G039082Y ^ 2) = (q11EdgeS004G039082Y * q11EdgeS004G039082Y) := pow_two q11EdgeS004G039082Y
  have hBridge16 : (q11EdgeS004G039082Y ^ 2) = N3.frac (2279759317678157175184900000000000000) (2058445644822359137724479513702434721) := hBridge15.trans hBridge14
  have hInt17 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2058445644822359137724479513702434721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((20319373551888031205293302222758072683527649 : Int) * 2058445644822359137724479513702434721 + (2279759317678157175184900000000000000 : Int) * 12865285280139744610777996960640217006250000) * (12865285280139744610777996960640217006250000 : Int) = (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 * 2058445644822359137724479513702434721 := rfl
  have hBridge21 : ((q11EdgeS004G039082P01U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G039082P01LogArgument = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := rfl
  have hInt23 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 = (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 := rfl
  have hBridge26 : ((q11EdgeS004G039082P01U ^ 2) + (q11EdgeS004G039082Y ^ 2)) = q11EdgeS004G039082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G039082P01AtanArgument_exact : q11EdgeS004G039082P01U / q11EdgeS004G039082Y = q11EdgeS004G039082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G039082P01U = N3.frac (4507701581947060435343) (3586821054937051722500) := rfl
  have hBridge2 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
  have hInt3 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1509887187070000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4507701581947060435343 : Int) * 1434728421974820689 * (3774717967675000000000 : Int) = (4507701581947060435343 : Int) * 3586821054937051722500 * (1509887187070000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G039082P01U / q11EdgeS004G039082Y) = N3.frac (4507701581947060435343) (3774717967675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G039082P01AtanArgument = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hInt10 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4507701581947060435343 : Int) * 3774717967675000000000 = (4507701581947060435343 : Int) * 3774717967675000000000 := rfl
  have hBridge13 : (q11EdgeS004G039082P01U / q11EdgeS004G039082Y) = q11EdgeS004G039082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G039082P01LogK : Int := 2
def q11EdgeS004G039082P01LogDown : Rat := ((369286158461 : Rat) / 549755813888)
def q11EdgeS004G039082P01LogUp : Rat := ((738572316923 : Rat) / 1099511627776)
def q11EdgeS004G039082P01LogY : Rat := ((-180469655427 : Rat) / 919041972349)
theorem q11EdgeS004G039082P01LogK_exact : logRed q11EdgeS004G039082P01LogArgument = q11EdgeS004G039082P01LogK := by
  have hBridge1 : q11EdgeS004G039082P01LogArgument = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := rfl
  have hInt2 : (12865285280139744610777996960640217006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (235557612044799923862118192215691154824849 : Int) * 34567869287376513550198927222758072683527649 + (-632922206193218882244902739483553005211687 : Int) * 12865285280139744610777996960640217006250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G039082P01LogArgument.num = (34567869287376513550198927222758072683527649 : Int) ∧ q11EdgeS004G039082P01LogArgument.den = (12865285280139744610777996960640217006250000 : Nat) := N3.canonical hInt2 (235557612044799923862118192215691154824849) (-632922206193218882244902739483553005211687) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 34567869287376513550198927222758072683527649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (34567869287376513550198927222758072683527649 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 34567869287376513550198927222758072683527649 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 143 ≤ 12865285280139744610777996960640217006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (12865285280139744610777996960640217006250000 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 12865285280139744610777996960640217006250000 = 143 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25730570560279489221555993921280434012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34567869287376513550198927222758072683527649 : Int) * 1 * (25730570560279489221555993921280434012500000 : Int) = (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G039082P01LogArgument / pow2z (1 : Int)) = N3.frac (34567869287376513550198927222758072683527649) (25730570560279489221555993921280434012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25730570560279489221555993921280434012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25730570560279489221555993921280434012499999 rfl
  have hInt41 : (4 : Int) * 25730570560279489221555993921280434012500000 < (34567869287376513550198927222758072683527649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 781325621011583764372805983152482000582946 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G039082P01LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 143 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G039082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G039082P01LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 34567869287376513550198927222758072683527649 : Int) - (Nat.log2 12865285280139744610777996960640217006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G039082P01LogArgument (1) he hBridge42
theorem q11EdgeS004G039082P01LogDown_exact : rdn (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK) = q11EdgeS004G039082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogArgument = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := rfl
  have hInt10 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34567869287376513550198927222758072683527649 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK) = N3.frac (34567869287376513550198927222758072683527649) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (738572316922 : Int) * 51461141120558978443111987842560868025000000 ≤ (34567869287376513550198927222758072683527649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50095505692269926510410989474289634842378624 rfl
  have hInt18 : (34567869287376513550198927222758072683527649 : Int) * 1099511627776 < ((738572316922 : Int)+1) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1365635428289051932700998368271233182621375 rfl
  have hBridge19 : (rdn (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK)) = N3.frac (738572316922) 1099511627776 := root129_rdn_cert (738572316922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P01LogDown = N3.frac (369286158461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738572316922 : Int) * 549755813888 = (369286158461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK)) = q11EdgeS004G039082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P01LogUp_exact : rup (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK) = q11EdgeS004G039082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G039082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G039082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G039082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogArgument = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := rfl
  have hInt10 : (12865285280139744610777996960640217006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (51461141120558978443111987842560868025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34567869287376513550198927222758072683527649 : Int) * 1 * (51461141120558978443111987842560868025000000 : Int) = (34567869287376513550198927222758072683527649 : Int) * 12865285280139744610777996960640217006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK) = N3.frac (34567869287376513550198927222758072683527649) (51461141120558978443111987842560868025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51461141120558978443111987842560868025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((738572316923 : Int)-1) * 51461141120558978443111987842560868025000000 < (34567869287376513550198927222758072683527649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50095505692269926510410989474289634842378623 rfl
  have hInt18 : (34567869287376513550198927222758072683527649 : Int) * 1099511627776 ≤ (738572316923 : Int) * 51461141120558978443111987842560868025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1365635428289051932700998368271233182621376 rfl
  have hBridge19 : (rup (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK)) = N3.frac (738572316923) 1099511627776 := root129_rup_cert (738572316923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G039082P01LogUp = N3.frac (738572316923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (738572316923 : Int) * 1099511627776 = (738572316923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G039082P01LogArgument / pow2z q11EdgeS004G039082P01LogK)) = q11EdgeS004G039082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G039082P01LogY_exact : logCoordinate q11EdgeS004G039082P01LogDown = q11EdgeS004G039082P01LogY := by
  have hBridge1 : q11EdgeS004G039082P01LogDown = N3.frac (369286158461) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((369286158461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-180469655427 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G039082P01LogDown - (1 : Rat)) = N3.frac (-180469655427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((369286158461 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (919041972349 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G039082P01LogDown + (1 : Rat)) = N3.frac (919041972349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-180469655427 : Int) * 549755813888 * (919041972349 : Int) = (-180469655427 : Int) * 549755813888 * (919041972349 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G039082P01LogDown - (1 : Rat)) / (q11EdgeS004G039082P01LogDown + (1 : Rat))) = N3.frac (-180469655427) (919041972349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G039082P01LogDown = ((q11EdgeS004G039082P01LogDown - (1 : Rat)) / (q11EdgeS004G039082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G039082P01LogDown = N3.frac (-180469655427) (919041972349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt23 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-180469655427 : Int) * 919041972349 = (-180469655427 : Int) * 919041972349 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G039082P01LogDown = q11EdgeS004G039082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G039082P01LogH0 : Rat := ((167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372 : Rat) / 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385)
def q11EdgeS004G039082P01LogH1 : Rat := ((200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009 : Rat) / 587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155)
def q11EdgeS004G039082P01LogH2 : Rat := ((47715860326221351634038525245052173502878556203019733142294064599284249952 : Rat) / 231991891086413055770306690195716427890733291235725599636173371649617559385)
def q11EdgeS004G039082P01LogH3 : Rat := ((8090331995519849857503942355989853002477018680935 : Rat) / 54932847143388398019915539594100932739775077661277)
def q11EdgeS004G039082P01LogH4 : Rat := ((9584143285100001881326772 : Rat) / 83619176546974867977202299)
def q11EdgeS004G039082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P01LogP1 : Rat := ((32569296529940110552329 : Rat) / 844638146939140080577801)
def q11EdgeS004G039082P01LogP2 : Rat := ((1060759076455168926539574152982682337447324241 : Rat) / 713413599264784389869032981741570555062013995601)
def q11EdgeS004G039082P01LogP3 : Rat := ((34548176907893809744508277240813107933769745957768416241149660707289 : Rat) / 602576340484189755247549844664198514001904652560326232821229536752253401)
def q11EdgeS004G039082P01LogP4 : Rat := ((1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081 : Rat) / 508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201)
def q11EdgeS004G039082P01LogP5 : Rat := ((36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649 : Rat) / 429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001)
def q11EdgeS004G039082P01LogP6 : Rat := ((1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521 : Rat) / 363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801)
theorem q11EdgeS004G039082P01LogH6_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 6 0 = q11EdgeS004G039082P01LogH6 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G039082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G039082P01LogH5_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 5 1 = q11EdgeS004G039082P01LogH5 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 844638146939140080577801 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH6)) = q11EdgeS004G039082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 5 0 q11EdgeS004G039082P01LogH6 q11EdgeS004G039082P01LogH5 q11EdgeS004G039082P01LogH6_exact hBridge32
theorem q11EdgeS004G039082P01LogH4_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 4 2 = q11EdgeS004G039082P01LogH4 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH4 = N3.frac (9584143285100001881326772) (83619176546974867977202299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9291019616330540886355811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (1 : Int) * (9291019616330540886355811 : Int) = (32569296529940110552329 : Int) * 844638146939140080577801 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH5) = N3.frac (32569296529940110552329) (9291019616330540886355811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9291019616330540886355811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83619176546974867977202299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9291019616330540886355811 + (32569296529940110552329 : Int) * 9) * (83619176546974867977202299 : Int) = (9584143285100001881326772 : Int) * 9 * 9291019616330540886355811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH5)) = N3.frac (9584143285100001881326772) (83619176546974867977202299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83619176546974867977202299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83619176546974867977202299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9584143285100001881326772 : Int) * 83619176546974867977202299 = (9584143285100001881326772 : Int) * 83619176546974867977202299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH5)) = q11EdgeS004G039082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 4 1 q11EdgeS004G039082P01LogH5 q11EdgeS004G039082P01LogH4 q11EdgeS004G039082P01LogH5_exact hBridge32
theorem q11EdgeS004G039082P01LogH3_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 3 3 = q11EdgeS004G039082P01LogH3 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH3 = N3.frac (8090331995519849857503942355989853002477018680935) (54932847143388398019915539594100932739775077661277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH4 = N3.frac (9584143285100001881326772) (83619176546974867977202299) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83619176546974867977202299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7847549591912628288559362799157276105682153951611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (9584143285100001881326772 : Int) * (7847549591912628288559362799157276105682153951611 : Int) = (34683200515317366992082793833225270970694961332 : Int) * 844638146939140080577801 * 83619176546974867977202299 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH4) = N3.frac (34683200515317366992082793833225270970694961332) (7847549591912628288559362799157276105682153951611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7847549591912628288559362799157276105682153951611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54932847143388398019915539594100932739775077661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7847549591912628288559362799157276105682153951611 + (34683200515317366992082793833225270970694961332 : Int) * 7) * (54932847143388398019915539594100932739775077661277 : Int) = (8090331995519849857503942355989853002477018680935 : Int) * 7 * 7847549591912628288559362799157276105682153951611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH4)) = N3.frac (8090331995519849857503942355989853002477018680935) (54932847143388398019915539594100932739775077661277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54932847143388398019915539594100932739775077661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54932847143388398019915539594100932739775077661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8090331995519849857503942355989853002477018680935 : Int) * 54932847143388398019915539594100932739775077661277 = (8090331995519849857503942355989853002477018680935 : Int) * 54932847143388398019915539594100932739775077661277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH4)) = q11EdgeS004G039082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 3 2 q11EdgeS004G039082P01LogH4 q11EdgeS004G039082P01LogH3 q11EdgeS004G039082P01LogH4_exact hBridge32
theorem q11EdgeS004G039082P01LogH2_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 2 4 = q11EdgeS004G039082P01LogH2 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH2 = N3.frac (47715860326221351634038525245052173502878556203019733142294064599284249952) (231991891086413055770306690195716427890733291235725599636173371649617559385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH3 = N3.frac (8090331995519849857503942355989853002477018680935) (54932847143388398019915539594100932739775077661277) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54932847143388398019915539594100932739775077661277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46398378217282611154061338039143285578146658247145119927234674329923511877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (8090331995519849857503942355989853002477018680935 : Int) * (46398378217282611154061338039143285578146658247145119927234674329923511877 : Int) = (263496421787748095995437441181777584946379591174922643011878053872147615 : Int) * 844638146939140080577801 * 54932847143388398019915539594100932739775077661277 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH3) = N3.frac (263496421787748095995437441181777584946379591174922643011878053872147615) (46398378217282611154061338039143285578146658247145119927234674329923511877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46398378217282611154061338039143285578146658247145119927234674329923511877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (231991891086413055770306690195716427890733291235725599636173371649617559385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46398378217282611154061338039143285578146658247145119927234674329923511877 + (263496421787748095995437441181777584946379591174922643011878053872147615 : Int) * 5) * (231991891086413055770306690195716427890733291235725599636173371649617559385 : Int) = (47715860326221351634038525245052173502878556203019733142294064599284249952 : Int) * 5 * 46398378217282611154061338039143285578146658247145119927234674329923511877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH3)) = N3.frac (47715860326221351634038525245052173502878556203019733142294064599284249952) (231991891086413055770306690195716427890733291235725599636173371649617559385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (231991891086413055770306690195716427890733291235725599636173371649617559385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (231991891086413055770306690195716427890733291235725599636173371649617559385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47715860326221351634038525245052173502878556203019733142294064599284249952 : Int) * 231991891086413055770306690195716427890733291235725599636173371649617559385 = (47715860326221351634038525245052173502878556203019733142294064599284249952 : Int) * 231991891086413055770306690195716427890733291235725599636173371649617559385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH3)) = q11EdgeS004G039082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 2 3 q11EdgeS004G039082P01LogH3 q11EdgeS004G039082P01LogH2 q11EdgeS004G039082P01LogH3_exact hBridge32
theorem q11EdgeS004G039082P01LogH1_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 1 5 = q11EdgeS004G039082P01LogH1 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH1 = N3.frac (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009) (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH2 = N3.frac (47715860326221351634038525245052173502878556203019733142294064599284249952) (231991891086413055770306690195716427890733291235725599636173371649617559385) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (231991891086413055770306690195716427890733291235725599636173371649617559385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (47715860326221351634038525245052173502878556203019733142294064599284249952 : Int) * (195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385 : Int) = (1554072004145908059266316791522145513536198940957755112093255291632858557666613538888445211738208 : Int) * 844638146939140080577801 * 231991891086413055770306690195716427890733291235725599636173371649617559385 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH2) = N3.frac (1554072004145908059266316791522145513536198940957755112093255291632858557666613538888445211738208) (195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385 + (1554072004145908059266316791522145513536198940957755112093255291632858557666613538888445211738208 : Int) * 3) * (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 : Int) = (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009 : Int) * 3 * 195949200992134732504316835429097137487450975338213961582911976074359255308263477212754326230212385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH2)) = N3.frac (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009) (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009 : Int) * 587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 = (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009 : Int) * 587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH2)) = q11EdgeS004G039082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 1 4 q11EdgeS004G039082P01LogH2 q11EdgeS004G039082P01LogH1 q11EdgeS004G039082P01LogH2_exact hBridge32
theorem q11EdgeS004G039082P01LogH0_exact : hsum (q11EdgeS004G039082P01LogY ^ 2) 0 6 = q11EdgeS004G039082P01LogH0 := by
  have hBridge1 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt2 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge6 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge8 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G039082P01LogH0 = N3.frac (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372) (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G039082P01LogH1 = N3.frac (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009) (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155) := rfl
  have hInt19 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32569296529940110552329 : Int) * (200611417004572456682115785803663574028059572161087226919191741949257830981263317829419661865427009 : Int) * (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) = (2177924242571130066863169491307097271748009063974180170764647369871191691426100153330721864350936113682796921633474817987 : Int) * 844638146939140080577801 * 587847602976404197512950506287291412462352926014641884748735928223077765924790431638262978690637155 := rfl
  have hBridge23 : ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH1) = N3.frac (2177924242571130066863169491307097271748009063974180170764647369871191691426100153330721864350936113682796921633474817987) (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 + (2177924242571130066863169491307097271748009063974180170764647369871191691426100153330721864350936113682796921633474817987 : Int) * 1) * (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) = (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372 : Int) * 1 * 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH1)) = N3.frac (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372) (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372 : Int) * 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 = (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372 : Int) * 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G039082P01LogY ^ 2) * q11EdgeS004G039082P01LogH1)) = q11EdgeS004G039082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 0 5 q11EdgeS004G039082P01LogH1 q11EdgeS004G039082P01LogH0 q11EdgeS004G039082P01LogH1_exact hBridge32
theorem q11EdgeS004G039082P01LogP0_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P01LogP0 := by
  have hBridge1 : q11EdgeS004G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G039082P01LogP1_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P01LogP1 := by
  have hBridge1 : q11EdgeS004G039082P01LogP1 = N3.frac (32569296529940110552329) (844638146939140080577801) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32569296529940110552329 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 1 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP0 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32569296529940110552329 : Int) * 844638146939140080577801 = (32569296529940110552329 : Int) * 844638146939140080577801 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP0 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 0 q11EdgeS004G039082P01LogP0 q11EdgeS004G039082P01LogP1 q11EdgeS004G039082P01LogP0_exact hBridge19
theorem q11EdgeS004G039082P01LogP2_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P01LogP2 := by
  have hBridge1 : q11EdgeS004G039082P01LogP2 = N3.frac (1060759076455168926539574152982682337447324241) (713413599264784389869032981741570555062013995601) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP1 = N3.frac (32569296529940110552329) (844638146939140080577801) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713413599264784389869032981741570555062013995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32569296529940110552329 : Int) * (32569296529940110552329 : Int) * (713413599264784389869032981741570555062013995601 : Int) = (1060759076455168926539574152982682337447324241 : Int) * 844638146939140080577801 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP1 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (1060759076455168926539574152982682337447324241) (713413599264784389869032981741570555062013995601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713413599264784389869032981741570555062013995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713413599264784389869032981741570555062013995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1060759076455168926539574152982682337447324241 : Int) * 713413599264784389869032981741570555062013995601 = (1060759076455168926539574152982682337447324241 : Int) * 713413599264784389869032981741570555062013995601 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP1 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 1 q11EdgeS004G039082P01LogP1 q11EdgeS004G039082P01LogP2 q11EdgeS004G039082P01LogP1_exact hBridge19
theorem q11EdgeS004G039082P01LogP3_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P01LogP3 := by
  have hBridge1 : q11EdgeS004G039082P01LogP3 = N3.frac (34548176907893809744508277240813107933769745957768416241149660707289) (602576340484189755247549844664198514001904652560326232821229536752253401) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP2 = N3.frac (1060759076455168926539574152982682337447324241) (713413599264784389869032981741570555062013995601) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (713413599264784389869032981741570555062013995601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (602576340484189755247549844664198514001904652560326232821229536752253401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1060759076455168926539574152982682337447324241 : Int) * (32569296529940110552329 : Int) * (602576340484189755247549844664198514001904652560326232821229536752253401 : Int) = (34548176907893809744508277240813107933769745957768416241149660707289 : Int) * 713413599264784389869032981741570555062013995601 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP2 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (34548176907893809744508277240813107933769745957768416241149660707289) (602576340484189755247549844664198514001904652560326232821229536752253401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (602576340484189755247549844664198514001904652560326232821229536752253401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (602576340484189755247549844664198514001904652560326232821229536752253401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34548176907893809744508277240813107933769745957768416241149660707289 : Int) * 602576340484189755247549844664198514001904652560326232821229536752253401 = (34548176907893809744508277240813107933769745957768416241149660707289 : Int) * 602576340484189755247549844664198514001904652560326232821229536752253401 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP2 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 2 q11EdgeS004G039082P01LogP2 q11EdgeS004G039082P01LogP3 q11EdgeS004G039082P01LogP2_exact hBridge19
theorem q11EdgeS004G039082P01LogP4_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P01LogP4 := by
  have hBridge1 : q11EdgeS004G039082P01LogP4 = N3.frac (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081) (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP3 = N3.frac (34548176907893809744508277240813107933769745957768416241149660707289) (602576340484189755247549844664198514001904652560326232821229536752253401) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (602576340484189755247549844664198514001904652560326232821229536752253401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34548176907893809744508277240813107933769745957768416241149660707289 : Int) * (32569296529940110552329 : Int) * (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 : Int) = (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081 : Int) * 602576340484189755247549844664198514001904652560326232821229536752253401 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP3 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081) (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081 : Int) * 508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 = (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081 : Int) * 508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP3 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 3 q11EdgeS004G039082P01LogP3 q11EdgeS004G039082P01LogP4 q11EdgeS004G039082P01LogP3_exact hBridge19
theorem q11EdgeS004G039082P01LogP5_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P01LogP5 := by
  have hBridge1 : q11EdgeS004G039082P01LogP5 = N3.frac (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649) (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP4 = N3.frac (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081) (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1125209818282022916087239863589973772256402419948238027492170552344174094285361410586226081 : Int) * (32569296529940110552329 : Int) * (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 : Int) = (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649 : Int) * 508958963615934370141082689426226331136236299579776523591979158634699364437047992760400847351201 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP4 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649) (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649 : Int) * 429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 = (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649 : Int) * 429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP4 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 4 q11EdgeS004G039082P01LogP4 q11EdgeS004G039082P01LogP5 q11EdgeS004G039082P01LogP4_exact hBridge19
theorem q11EdgeS004G039082P01LogP6_exact : (q11EdgeS004G039082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P01LogP6 := by
  have hBridge1 : q11EdgeS004G039082P01LogP6 = N3.frac (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521) (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801) := rfl
  have hBridge2 : q11EdgeS004G039082P01LogP5 = N3.frac (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649) (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001) := rfl
  have hBridge3 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hInt4 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge8 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge10 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge9.trans hBridge8
  have hInt11 : (429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36647292230027231327769725835945576547660160693869939284090587204755148087067290638800461393368172397688575092649 : Int) * (32569296529940110552329 : Int) * (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 : Int) = (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521 : Int) * 429886155896628024554704533014958115343541771249517471624158297901640011951979952049812728279480463391773065236451289001 * 844638146939140080577801 := rfl
  have hBridge15 : (q11EdgeS004G039082P01LogP5 * (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521) (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521 : Int) * 363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 = (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521 : Int) * 363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 := rfl
  have hBridge19 : (q11EdgeS004G039082P01LogP5 * (q11EdgeS004G039082P01LogY ^ 2)) = q11EdgeS004G039082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01LogY ^ 2) 5 q11EdgeS004G039082P01LogP5 q11EdgeS004G039082P01LogP6 q11EdgeS004G039082P01LogP5_exact hBridge19
def q11EdgeS004G039082P01LogPositive : QI := ⟨((135843561505 : Rat) / 137438953472), ((1086748494995 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P01LogPositive_exact : logPos q11EdgeS004G039082P01LogArgument q11EdgeS004G039082P01LogK = q11EdgeS004G039082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G039082P01LogArgument q11EdgeS004G039082P01LogK q11EdgeS004G039082P01LogDown q11EdgeS004G039082P01LogUp q11EdgeS004G039082P01LogY q11EdgeS004G039082P01LogH0 q11EdgeS004G039082P01LogP6 q11EdgeS004G039082P01LogPositive
    q11EdgeS004G039082P01LogDown_exact q11EdgeS004G039082P01LogUp_exact q11EdgeS004G039082P01LogY_exact q11EdgeS004G039082P01LogH0_exact q11EdgeS004G039082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01LogDown = N3.frac (369286158461) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G039082P01LogUp = N3.frac (738572316923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P01LogY = N3.frac (-180469655427) (919041972349) := rfl
  have hBridge7 : q11EdgeS004G039082P01LogH0 = N3.frac (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372) (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385) := rfl
  have hBridge8 : q11EdgeS004G039082P01LogP6 = N3.frac (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521) (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (369286158461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 369286158460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G039082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (919041972349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919041972348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-180469655427 : Int) * 1 < (0 : Int) * 919041972349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180469655426 rfl
  have hBridge16 : q11EdgeS004G039082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G039082P01LogY) = N3.frac (180469655427) (919041972349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180469655427) (919041972349))
  have hInt18 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-180469655427 : Int) * (167684094262772919520424414702065971679011590995038406746065592062002596292938381692508622251950914519515427037667221083372 : Int) * (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) = (-30261890712191216379397796210079998773933162474813637332093529687370354972565977297390036125036086321854480384498562738808774479259844 : Int) * 919041972349 * 165506170020201789453561245210758874407263581931064226575300944692131404601512281539177900387599978405832630116033746265385 := rfl
  have hBridge22 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0) = N3.frac (-30261890712191216379397796210079998773933162474813637332093529687370354972565977297390036125036086321854480384498562738808774479259844) (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-30261890712191216379397796210079998773933162474813637332093529687370354972565977297390036125036086321854480384498562738808774479259844 : Int) * (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) = (-60523781424382432758795592420159997547866324949627274664187059374740709945131954594780072250072172643708960768997125477617548958519688 : Int) * 1 * 152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) = N3.frac (-60523781424382432758795592420159997547866324949627274664187059374740709945131954594780072250072172643708960768997125477617548958519688) (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (333702528262608480845763179110721803367650071120980829503788007390402022770084130222403033809391697649106167361719296242319064474952434061262206984078885549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180469655427 : Int) * (1193576527659127080998743763542204138677967571968645587765275271274259753666534001275057078366856793889651509878409227688604243737729521 : Int) * (333702528262608480845763179110721803367650071120980829503788007390402022770084130222403033809391697649106167361719296242319064474952434061262206984078885549 : Int) = (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 919041972349 * 363098246111318181399568477817324761539186514262707401165463990782409108500458509370171631333505406338191462434852187417350783481189051316066801 := rfl
  have hBridge32 : ((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) = N3.frac (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467) (333702528262608480845763179110721803367650071120980829503788007390402022770084130222403033809391697649106167361719296242319064474952434061262206984078885549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (919041972349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-180469655427 : Int) * (-180469655427 : Int) * (844638146939140080577801 : Int) = (32569296529940110552329 : Int) * 919041972349 * 919041972349 := rfl
  have hBridge37 : (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) = N3.frac (32569296529940110552329) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G039082P01LogY ^ 2) = (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogY) := pow_two q11EdgeS004G039082P01LogY
  have hBridge39 : (q11EdgeS004G039082P01LogY ^ 2) = N3.frac (32569296529940110552329) (844638146939140080577801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 844638146939140080577801 - (32569296529940110552329 : Int) * 1) * (844638146939140080577801 : Int) = (812068850409199970025472 : Int) * 1 * 844638146939140080577801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2)) = N3.frac (812068850409199970025472) (844638146939140080577801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (333702528262608480845763179110721803367650071120980829503788007390402022770084130222403033809391697649106167361719296242319064474952434061262206984078885549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (844638146939140080577801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (320834939182999060246864489520088205709875244902453822279404251520468092588461220313995003159966752071479864434412304578867135207290002142969545881685065728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (812068850409199970025472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 844638146939140080577801 * (320834939182999060246864489520088205709875244902453822279404251520468092588461220313995003159966752071479864434412304578867135207290002142969545881685065728 : Int) = (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 333702528262608480845763179110721803367650071120980829503788007390402022770084130222403033809391697649106167361719296242319064474952434061262206984078885549 * (812068850409199970025472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))) = N3.frac (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467) (320834939182999060246864489520088205709875244902453822279404251520468092588461220313995003159966752071479864434412304578867135207290002142969545881685065728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (320834939182999060246864489520088205709875244902453822279404251520468092588461220313995003159966752071479864434412304578867135207290002142969545881685065728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * (160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 : Int) = (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 1 * 320834939182999060246864489520088205709875244902453822279404251520468092588461220313995003159966752071479864434412304578867135207290002142969545881685065728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2)))) = N3.frac (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467) (160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G039082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G039082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G039082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G039082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((738572316923 : Int) * 549755813888 - (369286158461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (738572316922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (369286158461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (738572316922 : Int) = (1 : Int) * 1099511627776 * (369286158461 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) / q11EdgeS004G039082P01LogDown) = N3.frac (1) (738572316922) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-60523781424382432758795592420159997547866324949627274664187059374740709945131954594780072250072172643708960768997125477617548958519688 : Int) * 160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 - (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365) * (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) = (-2234067171344421776048603637934124802121089113843142679505031847434609852698216291270418010455791831962012036268858626569426138065950035175513548909614047833 : Int) * 152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 * 160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) = N3.frac (-2234067171344421776048603637934124802121089113843142679505031847434609852698216291270418010455791831962012036268858626569426138065950035175513548909614047833) (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G039082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2234067171344421776048603637934124802121089113843142679505031847434609852698216291270418010455791831962012036268858626569426138065950035175513548909614047833 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) * (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Int) = (529235553917807053426690267331958398088441112330640429986447017743400391088690233820819335888945246139017061288535971909427714377333203925561426106663340194340603207059191 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogK : Rat) * L2.lo)) = N3.frac (529235553917807053426690267331958398088441112330640429986447017743400391088690233820819335888945246139017061288535971909427714377333203925561426106663340194340603207059191) (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-60523781424382432758795592420159997547866324949627274664187059374740709945131954594780072250072172643708960768997125477617548958519688 : Int) * 160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 + (215404344672397799219447606026326745879306131029861293271883115162669608958693291071489129582623981490319367048866799987859595521917969214195760467 : Int) * 152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365) * (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) = (-2234067156266117648980757692572792380278216902291713507414741318402791791311343664161887635451552761178333331946502933148750138915778348641255703915910815143 : Int) * 152107116931295185754380153740564266130306700629843824944360801778099408665657581613913039088212535736526229147421830896782843185839365 * 160417469591499530123432244760044102854937622451226911139702125760234046294230610156997501579983376035739932217206152289433567603645001071484772940842532864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) = N3.frac (-2234067156266117648980757692572792380278216902291713507414741318402791791311343664161887635451552761178333331946502933148750138915778348641255703915910815143) (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (738572316922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2234067156266117648980757692572792380278216902291713507414741318402791791311343664161887635451552761178333331946502933148750138915778348641255703915910815143 : Int) * 738572316922 + (1 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) * (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) = (-2234067156258515669720146658952576434398162495407455671735848613475099239593394275254182171464745984143024619218234000181950095553821988925216995284819533223 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 * 738572316922 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) / q11EdgeS004G039082P01LogDown)) = N3.frac (-2234067156258515669720146658952576434398162495407455671735848613475099239593394275254182171464745984143024619218234000181950095553821988925216995284819533223) (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G039082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2234067156258515669720146658952576434398162495407455671735848613475099239593394275254182171464745984143024619218234000181950095553821988925216995284819533223 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240) * (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Int) = (529235555356511172759927553122683470456258693084814671526309542494214494871782843685955694362879609554732969545183412124536379630718030291085422779965958667870794066458889 : Int) * 5614611435702483554320128566601543599922816785792941889889574401608191620298071355494912555299418161250897627602215330130174866127575037501967052929488650240 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) / q11EdgeS004G039082P01LogDown)) + ((q11EdgeS004G039082P01LogK : Rat) * L2.hi)) = N3.frac (529235555356511172759927553122683470456258693084814671526309542494214494871782843685955694362879609554732969545183412124536379630718030291085422779965958667870794066458889) (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1086748492040 : Int) * 535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 ≤ (529235553917807053426690267331958398088441112330640429986447017743400391088690233820819335888945246139017061288535971909427714377333203925561426106663340194340603207059191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319341498550744019189404042571424528581285423109418952123831980640871968992436126642694698238546507039213990249670975770445549728819701584794639527724815163377070391689216 rfl
  have hInt115 : (529235553917807053426690267331958398088441112330640429986447017743400391088690233820819335888945246139017061288535971909427714377333203925561426106663340194340603207059191 : Int) * 1099511627776 < ((1086748492040 : Int)+1) * 535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 216109573732283968702759097401409448156959280735885717245825001934372135421366149538994807843932794532717622490103282855555318699179321614474374156499184836622929608310783 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogK : Rat) * L2.lo))) = N3.frac (1086748492040) 1099511627776 := root129_rdn_cert (1086748492040 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1086748494995 : Int)-1) * 535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 < (529235555356511172759927553122683470456258693084814671526309542494214494871782843685955694362879609554732969545183412124536379630718030291085422779965958667870794066458889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468782110610347665155728165254364055458880286303867014185809485096542630792705623808516916790831331197935320414283116035722144316116720396299136004297336061895368574500863 rfl
  have hInt119 : (529235555356511172759927553122683470456258693084814671526309542494214494871782843685955694362879609554732969545183412124536379630718030291085422779965958667870794066458889 : Int) * 1099511627776 ≤ (1086748494995 : Int) * 535451072283027987892163139972833976738244703845304669369656982575244104413802276181689506082479301571931612739774258626000868427999023199269013684224000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66668961672680322736434974718469921279364417541437655183847497478701473621096652373172589291647970373996292325491142590278724111882302802969877679926663938104631425499136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) / q11EdgeS004G039082P01LogDown)) + ((q11EdgeS004G039082P01LogK : Rat) * L2.hi))) = N3.frac (1086748494995) 1099511627776 := root129_rup_cert (1086748494995 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G039082P01LogPositive.lo = N3.frac (135843561505) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G039082P01LogPositive.hi = N3.frac (1086748494995) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1086748492040 : Int) * 137438953472 = (135843561505 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogK : Rat) * L2.lo))) = q11EdgeS004G039082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1086748494995 : Int) * 1099511627776 = (1086748494995 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G039082P01LogY * q11EdgeS004G039082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G039082P01LogY) * q11EdgeS004G039082P01LogP6) / ((1 : Rat) - (q11EdgeS004G039082P01LogY ^ 2))))) + ((q11EdgeS004G039082P01LogUp - q11EdgeS004G039082P01LogDown) / q11EdgeS004G039082P01LogDown)) + ((q11EdgeS004G039082P01LogK : Rat) * L2.hi))) = q11EdgeS004G039082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G039082P01LogValue : QI := ⟨((135843561505 : Rat) / 137438953472), ((1086748494995 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G039082P01LogValue_exact : logI q11EdgeS004G039082P01LogArgument = q11EdgeS004G039082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G039082P01LogArgument q11EdgeS004G039082P01LogK q11EdgeS004G039082P01LogPositive q11EdgeS004G039082P01LogValue q11EdgeS004G039082P01LogK_exact q11EdgeS004G039082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01LogArgument = N3.frac (34567869287376513550198927222758072683527649) (12865285280139744610777996960640217006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12865285280139744610777996960640217006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12865285280139744610777996960640217006249999 rfl
  have hInt7 : (0 : Int) * 12865285280139744610777996960640217006250000 < (34567869287376513550198927222758072683527649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34567869287376513550198927222758072683527648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G039082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P01LogPositive.lo = N3.frac (135843561505) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G039082P01LogPositive.hi = N3.frac (1086748494995) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G039082P01LogValue.lo = N3.frac (135843561505) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G039082P01LogValue.hi = N3.frac (1086748494995) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135843561505 : Int) * 137438953472 = (135843561505 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G039082P01LogPositive.lo = q11EdgeS004G039082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1086748494995 : Int) * 1099511627776 = (1086748494995 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G039082P01LogPositive.hi = q11EdgeS004G039082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G039082P01AtanMagnitude : Rat := ((4507701581947060435343 : Rat) / 3774717967675000000000)
def q11EdgeS004G039082P01AtanReduced : Rat := ((3774717967675000000000 : Rat) / 4507701581947060435343)
def q11EdgeS004G039082P01AtanRatio : Rat := ((1575767124858818693971 : Rat) / 29354960230813241741372)
def q11EdgeS004G039082P01AtanDown : Rat := ((14755379183 : Rat) / 274877906944)
def q11EdgeS004G039082P01AtanUp : Rat := ((59021516733 : Rat) / 1099511627776)
def q11EdgeS004G039082P01AtanIndex : Nat := 3
theorem q11EdgeS004G039082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G039082P01AtanArgument = q11EdgeS004G039082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G039082P01AtanArgument = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt5 : (0 : Int) * 3774717967675000000000 ≤ (4507701581947060435343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4507701581947060435343 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G039082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G039082P01AtanMagnitude = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hInt8 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4507701581947060435343 : Int) * 3774717967675000000000 = (4507701581947060435343 : Int) * 3774717967675000000000 := rfl
  have hBridge11 : q11EdgeS004G039082P01AtanArgument = q11EdgeS004G039082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G039082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G039082P01AtanMagnitude = q11EdgeS004G039082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G039082P01AtanMagnitude = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt5 : (1 : Int) * 3774717967675000000000 < (4507701581947060435343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732983614272060435342 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3774717967675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3774717967675000000000 * (4507701581947060435343 : Int) = (3774717967675000000000 : Int) * 1 * (4507701581947060435343 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G039082P01AtanMagnitude) = N3.frac (3774717967675000000000) (4507701581947060435343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G039082P01AtanReduced = N3.frac (3774717967675000000000) (4507701581947060435343) := rfl
  have hInt14 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3774717967675000000000 : Int) * 4507701581947060435343 = (3774717967675000000000 : Int) * 4507701581947060435343 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G039082P01AtanMagnitude) = q11EdgeS004G039082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G039082P01AtanIndex_exact : atIdx q11EdgeS004G039082P01AtanReduced = q11EdgeS004G039082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G039082P01AtanReduced = N3.frac (3774717967675000000000) (4507701581947060435343) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4507701581947060435343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4507701581947060435342 rfl
  have hInt12 : (1 : Int) * 4507701581947060435343 ≤ (3774717967675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25690042159452939564657 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4507701581947060435343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4507701581947060435342 rfl
  have hInt24 : (3 : Int) * 4507701581947060435343 ≤ (3774717967675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16674638995558818693971 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (4507701581947060435343 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4507701581947060435342 rfl
  have hInt36 : (5 : Int) * 4507701581947060435343 ≤ (3774717967675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7659235831664697823285 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G039082P01AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G039082P01AtanIndex]
theorem q11EdgeS004G039082P01AtanRatio_exact : (q11EdgeS004G039082P01AtanReduced - (q11EdgeS004G039082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G039082P01AtanReduced * ((q11EdgeS004G039082P01AtanIndex : Rat) / 4)) = q11EdgeS004G039082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G039082P01AtanReduced = N3.frac (3774717967675000000000) (4507701581947060435343) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G039082P01AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G039082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G039082P01AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18030806327788241741372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3774717967675000000000 : Int) * 4 - (3 : Int) * 4507701581947060435343) * (18030806327788241741372 : Int) = (1575767124858818693971 : Int) * 4507701581947060435343 * 4 := rfl
  have hBridge16 : (q11EdgeS004G039082P01AtanReduced - ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1575767124858818693971) (18030806327788241741372) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3774717967675000000000 : Int) * (3 : Int) * (4507701581947060435343 : Int) = (2831038475756250000000 : Int) * 4507701581947060435343 * 4 := rfl
  have hBridge22 : (q11EdgeS004G039082P01AtanReduced * ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (2831038475756250000000) (4507701581947060435343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4507701581947060435343 + (2831038475756250000000 : Int) * 1) * (4507701581947060435343 : Int) = (7338740057703310435343 : Int) * 1 * 4507701581947060435343 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G039082P01AtanReduced * ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (7338740057703310435343) (4507701581947060435343) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18030806327788241741372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4507701581947060435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29354960230813241741372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7338740057703310435343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1575767124858818693971 : Int) * 4507701581947060435343 * (29354960230813241741372 : Int) = (1575767124858818693971 : Int) * 18030806327788241741372 * (7338740057703310435343 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P01AtanReduced - ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P01AtanReduced * ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1575767124858818693971) (29354960230813241741372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G039082P01AtanRatio = N3.frac (1575767124858818693971) (29354960230813241741372) := rfl
  have hInt35 : (29354960230813241741372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29354960230813241741372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1575767124858818693971 : Int) * 29354960230813241741372 = (1575767124858818693971 : Int) * 29354960230813241741372 := rfl
  have hBridge38 : ((q11EdgeS004G039082P01AtanReduced - ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G039082P01AtanReduced * ((q11EdgeS004G039082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G039082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G039082P01AtanDown_exact : rdn q11EdgeS004G039082P01AtanRatio = q11EdgeS004G039082P01AtanDown := by
  have hBridge1 : q11EdgeS004G039082P01AtanRatio = N3.frac (1575767124858818693971) (29354960230813241741372) := rfl
  have hInt2 : 0 < (29354960230813241741372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (59021516732 : Int) * 29354960230813241741372 ≤ (1575767124858818693971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19288846990964292702192 rfl
  have hInt4 : (1575767124858818693971 : Int) * 1099511627776 < ((59021516732 : Int)+1) * 29354960230813241741372 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10066113239848949039179 rfl
  have hBridge5 : (rdn q11EdgeS004G039082P01AtanRatio) = N3.frac (59021516732) 1099511627776 := root129_rdn_cert (59021516732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59021516732 : Int) * 274877906944 = (14755379183 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G039082P01AtanRatio) = q11EdgeS004G039082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G039082P01AtanUp_exact : rup q11EdgeS004G039082P01AtanRatio = q11EdgeS004G039082P01AtanUp := by
  have hBridge1 : q11EdgeS004G039082P01AtanRatio = N3.frac (1575767124858818693971) (29354960230813241741372) := rfl
  have hInt2 : 0 < (29354960230813241741372 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((59021516733 : Int)-1) * 29354960230813241741372 < (1575767124858818693971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19288846990964292702191 rfl
  have hInt4 : (1575767124858818693971 : Int) * 1099511627776 ≤ (59021516733 : Int) * 29354960230813241741372 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10066113239848949039180 rfl
  have hBridge5 : (rup q11EdgeS004G039082P01AtanRatio) = N3.frac (59021516733) 1099511627776 := root129_rup_cert (59021516733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G039082P01AtanUp = N3.frac (59021516733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59021516733 : Int) * 1099511627776 = (59021516733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G039082P01AtanRatio) = q11EdgeS004G039082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G039082P01AtanH0 : Rat := ((8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G039082P01AtanH1 : Rat := ((37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G039082P01AtanH2 : Rat := ((298317994962354073786870904985864047004281426304957587572797867615110053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G039082P01AtanH3 : Rat := ((563926380329973543965135388906632047076669073919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G039082P01AtanH4 : Rat := ((829177010051550569883095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G039082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G039082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G039082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G039082P01AtanP1 : Rat := ((217721214834109747489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G039082P01AtanP2 : Rat := ((47402527388840570360816134148163341805121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G039082P01AtanP3 : Rat := ((10320535849305529182055521417664061922389570683089874757091169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G039082P01AtanP4 : Rat := ((2246999602849780421644962240512672285579833104375561521181057099289116186741824641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G039082P01AtanP5 : Rat := ((489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G039082P01AtanP6 : Rat := ((106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G039082P01AtanH6_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 6 0 = q11EdgeS004G039082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G039082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G039082P01AtanH5_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 5 1 = q11EdgeS004G039082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-217721214834109747489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH6)) = q11EdgeS004G039082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 5 0 q11EdgeS004G039082P01AtanH6 q11EdgeS004G039082P01AtanH5 q11EdgeS004G039082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b737bb6ee79a1633 : q11EdgeS004G039082P01AtanH4 = N3.frac (829177010051550569883095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanH4_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 4 2 = q11EdgeS004G039082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH4 = N3.frac (829177010051550569883095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b737bb6ee79a1633
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-217721214834109747489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-217721214834109747489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH5) = N3.frac (-217721214834109747489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-217721214834109747489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829177010051550569883095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH5)) = N3.frac (829177010051550569883095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829177010051550569883095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829177010051550569883095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH5)) = q11EdgeS004G039082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 4 1 q11EdgeS004G039082P01AtanH5 q11EdgeS004G039082P01AtanH4 q11EdgeS004G039082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f090439b60e791a3 : q11EdgeS004G039082P01AtanH3 = N3.frac (563926380329973543965135388906632047076669073919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanH3_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 3 3 = q11EdgeS004G039082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH3 = N3.frac (563926380329973543965135388906632047076669073919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f090439b60e791a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH4 = N3.frac (829177010051550569883095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_b737bb6ee79a1633
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-217721214834109747489 : Int) * (829177010051550569883095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-180529425940938419135122142195432418699798455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH4) = N3.frac (-180529425940938419135122142195432418699798455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-180529425940938419135122142195432418699798455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (563926380329973543965135388906632047076669073919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH4)) = N3.frac (563926380329973543965135388906632047076669073919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (563926380329973543965135388906632047076669073919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (563926380329973543965135388906632047076669073919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH4)) = q11EdgeS004G039082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 3 2 q11EdgeS004G039082P01AtanH4 q11EdgeS004G039082P01AtanH3 q11EdgeS004G039082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0e1e695f8735c5e : q11EdgeS004G039082P01AtanH2 = N3.frac (298317994962354073786870904985864047004281426304957587572797867615110053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanH2_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 2 4 = q11EdgeS004G039082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH2 = N3.frac (298317994962354073786870904985864047004281426304957587572797867615110053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0e1e695f8735c5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH3 = N3.frac (563926380329973543965135388906632047076669073919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f090439b60e791a3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-217721214834109747489 : Int) * (563926380329973543965135388906632047076669073919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-122778736602444051279391659801923581001446210434456019535792565639391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH3) = N3.frac (-122778736602444051279391659801923581001446210434456019535792565639391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-122778736602444051279391659801923581001446210434456019535792565639391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298317994962354073786870904985864047004281426304957587572797867615110053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH3)) = N3.frac (298317994962354073786870904985864047004281426304957587572797867615110053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298317994962354073786870904985864047004281426304957587572797867615110053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298317994962354073786870904985864047004281426304957587572797867615110053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH3)) = q11EdgeS004G039082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 2 3 q11EdgeS004G039082P01AtanH3 q11EdgeS004G039082P01AtanH2 q11EdgeS004G039082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e6b759ca800f82be : q11EdgeS004G039082P01AtanH1 = N3.frac (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanH1_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 1 5 = q11EdgeS004G039082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH1 = N3.frac (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e6b759ca800f82be
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH2 = N3.frac (298317994962354073786870904985864047004281426304957587572797867615110053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0e1e695f8735c5e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-217721214834109747489 : Int) * (298317994962354073786870904985864047004281426304957587572797867615110053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-64950156270079560692197041242178337713925186693991707581981800792974079244441438948775406917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH2) = N3.frac (-64950156270079560692197041242178337713925186693991707581981800792974079244441438948775406917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-64950156270079560692197041242178337713925186693991707581981800792974079244441438948775406917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH2)) = N3.frac (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH2)) = q11EdgeS004G039082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 1 4 q11EdgeS004G039082P01AtanH2 q11EdgeS004G039082P01AtanH1 q11EdgeS004G039082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5692f4f186cd1955 : q11EdgeS004G039082P01AtanH0 = N3.frac (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanH0_exact : hsum (-q11EdgeS004G039082P01AtanDown ^ 2) 0 6 = q11EdgeS004G039082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge8 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (-217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G039082P01AtanH0 = N3.frac (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5692f4f186cd1955
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G039082P01AtanH1 = N3.frac (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e6b759ca800f82be
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-217721214834109747489 : Int) * (37579474686391223313548679280563130078517210728252510204173893703275992340382020891320408101563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-8181848881548772560205971843790750031554641055164412004283431088818087140088139875343586898302519970869143796225307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH1) = N3.frac (-8181848881548772560205971843790750031554641055164412004283431088818087140088139875343586898302519970869143796225307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-8181848881548772560205971843790750031554641055164412004283431088818087140088139875343586898302519970869143796225307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH1)) = N3.frac (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G039082P01AtanDown ^ 2)) * q11EdgeS004G039082P01AtanH1)) = q11EdgeS004G039082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G039082P01AtanDown ^ 2) 0 5 q11EdgeS004G039082P01AtanH1 q11EdgeS004G039082P01AtanH0 q11EdgeS004G039082P01AtanH1_exact hBridge33
theorem q11EdgeS004G039082P01AtanP0_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G039082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G039082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_67a77b83508f1263 : q11EdgeS004G039082P01AtanP1 = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP1_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G039082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP1 = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_67a77b83508f1263
  have hBridge2 : q11EdgeS004G039082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP0 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217721214834109747489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (217721214834109747489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP0 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 0 q11EdgeS004G039082P01AtanP0 q11EdgeS004G039082P01AtanP1 q11EdgeS004G039082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_49210c9308fbfb89 : q11EdgeS004G039082P01AtanP2 = N3.frac (47402527388840570360816134148163341805121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP2_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G039082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP2 = N3.frac (47402527388840570360816134148163341805121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_49210c9308fbfb89
  have hBridge2 : q11EdgeS004G039082P01AtanP1 = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_67a77b83508f1263
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217721214834109747489 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (47402527388840570360816134148163341805121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP1 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (47402527388840570360816134148163341805121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47402527388840570360816134148163341805121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (47402527388840570360816134148163341805121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP1 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 1 q11EdgeS004G039082P01AtanP1 q11EdgeS004G039082P01AtanP2 q11EdgeS004G039082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f991998758b33188 : q11EdgeS004G039082P01AtanP3 = N3.frac (10320535849305529182055521417664061922389570683089874757091169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP3_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G039082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP3 = N3.frac (10320535849305529182055521417664061922389570683089874757091169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f991998758b33188
  have hBridge2 : q11EdgeS004G039082P01AtanP2 = N3.frac (47402527388840570360816134148163341805121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_49210c9308fbfb89
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47402527388840570360816134148163341805121 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10320535849305529182055521417664061922389570683089874757091169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP2 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (10320535849305529182055521417664061922389570683089874757091169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10320535849305529182055521417664061922389570683089874757091169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10320535849305529182055521417664061922389570683089874757091169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP2 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 2 q11EdgeS004G039082P01AtanP2 q11EdgeS004G039082P01AtanP3 q11EdgeS004G039082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6fae1744ba97333f : q11EdgeS004G039082P01AtanP4 = N3.frac (2246999602849780421644962240512672285579833104375561521181057099289116186741824641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP4_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G039082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP4 = N3.frac (2246999602849780421644962240512672285579833104375561521181057099289116186741824641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fae1744ba97333f
  have hBridge2 : q11EdgeS004G039082P01AtanP3 = N3.frac (10320535849305529182055521417664061922389570683089874757091169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f991998758b33188
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10320535849305529182055521417664061922389570683089874757091169 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (2246999602849780421644962240512672285579833104375561521181057099289116186741824641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP3 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (2246999602849780421644962240512672285579833104375561521181057099289116186741824641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2246999602849780421644962240512672285579833104375561521181057099289116186741824641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (2246999602849780421644962240512672285579833104375561521181057099289116186741824641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP3 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 3 q11EdgeS004G039082P01AtanP3 q11EdgeS004G039082P01AtanP4 q11EdgeS004G039082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b694bc31813bade0 : q11EdgeS004G039082P01AtanP5 = N3.frac (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP5_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G039082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP5 = N3.frac (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b694bc31813bade0
  have hBridge2 : q11EdgeS004G039082P01AtanP4 = N3.frac (2246999602849780421644962240512672285579833104375561521181057099289116186741824641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fae1744ba97333f
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2246999602849780421644962240512672285579833104375561521181057099289116186741824641 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP4 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP4 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 4 q11EdgeS004G039082P01AtanP4 q11EdgeS004G039082P01AtanP5 q11EdgeS004G039082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bad0eea49915de3 : q11EdgeS004G039082P01AtanP6 = N3.frac (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanP6_exact : (q11EdgeS004G039082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G039082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G039082P01AtanP6 = N3.frac (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bad0eea49915de3
  have hBridge2 : q11EdgeS004G039082P01AtanP5 = N3.frac (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b694bc31813bade0
  have hBridge3 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14755379183 : Int) * (14755379183 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (217721214834109747489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G039082P01AtanDown ^ 2) = (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanDown) := pow_two q11EdgeS004G039082P01AtanDown
  have hBridge10 : (q11EdgeS004G039082P01AtanDown ^ 2) = N3.frac (217721214834109747489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (489219483264216324374886688285954396843560723431639052964689066915461175302616269342840094939628076449 : Int) * (217721214834109747489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G039082P01AtanP5 * (q11EdgeS004G039082P01AtanDown ^ 2)) = N3.frac (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G039082P01AtanP5 * (q11EdgeS004G039082P01AtanDown ^ 2)) = q11EdgeS004G039082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G039082P01AtanDown ^ 2) 5 q11EdgeS004G039082P01AtanP5 q11EdgeS004G039082P01AtanP6 q11EdgeS004G039082P01AtanP5_exact hBridge19
def q11EdgeS004G039082P01AtanSeries : QI := ⟨((123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657 : Rat) / (45045 * 2 ^ 494)), ((123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G039082P01AtanShifted : QI := ⟨((153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081 : Rat) / (4295825958251953125 * 2 ^ 494)), ((153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G039082P01AtanPositive : QI := ⟨((191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Rat) / (4295825958251953125 * 2 ^ 494)), ((191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G039082P01AtanValue : QI := ⟨((240151737629 : Rat) / 274877906944), ((480303475259 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0058e020a2d5f7d0 : q11EdgeS004G039082P01AtanSeries.lo = N3.frac (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bd9b348e6af37db3 : q11EdgeS004G039082P01AtanSeries.hi = N3.frac (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanSeries_exact : atser q11EdgeS004G039082P01AtanRatio = q11EdgeS004G039082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G039082P01AtanRatio q11EdgeS004G039082P01AtanDown q11EdgeS004G039082P01AtanUp q11EdgeS004G039082P01AtanH0 q11EdgeS004G039082P01AtanP6 q11EdgeS004G039082P01AtanSeries
    q11EdgeS004G039082P01AtanDown_exact q11EdgeS004G039082P01AtanUp_exact q11EdgeS004G039082P01AtanH0_exact q11EdgeS004G039082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01AtanDown = N3.frac (14755379183) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G039082P01AtanUp = N3.frac (59021516733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G039082P01AtanH0 = N3.frac (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5692f4f186cd1955
  have hBridge7 : q11EdgeS004G039082P01AtanP6 = N3.frac (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bad0eea49915de3
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14755379183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14755379183 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G039082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14755379183 : Int) * (8524815118025130631848973649843560614631026394705008882023268859268146033999776533159058448925212023491316230354594533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (125786879531431700596039982592817205499725332090353829483636244247657358605084312884027080265151342215285074486644216880633806539 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) = N3.frac (125786879531431700596039982592817205499725332090353829483636244247657358605084312884027080265151342215285074486644216880633806539) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14755379183 : Int) * (106513460216800600553732660679866021768602684964806434278485018803129336895006776579122547260750645073159050632450177786561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) = N3.frac (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat)) = N3.frac (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((125786879531431700596039982592817205499725332090353829483636244247657358605084312884027080265151342215285074486644216880633806539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) - ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat))) = N3.frac (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((125786879531431700596039982592817205499725332090353829483636244247657358605084312884027080265151342215285074486644216880633806539 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1571646493592278248272445174342897724833464900727611947977215471225058192877176847779516786257213741266312567750098337596471196559663 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123554442727870941753985921888350034003147247416806877923884478886482050227378975605186061584534874458764232593270136275687106697899635437755056128126247 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) + ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat))) = N3.frac (123554442727870941753985921888350034003147247416806877923884478886482050227378975605186061584534874458764232593270136275687106697899635437755056128126247) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59021516733 : Int) * 274877906944 - (14755379183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS004G039082P01AtanUp - q11EdgeS004G039082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((123554442727870941753985921888350034003147247416806877923884478886482050227378975605186061584534874458764232593270136275687106697899635437755056128126247 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) + ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P01AtanUp - q11EdgeS004G039082P01AtanDown)) = N3.frac (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G039082P01AtanSeries.lo = N3.frac (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0058e020a2d5f7d0
  have hBridge52 : q11EdgeS004G039082P01AtanSeries.hi = N3.frac (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd9b348e6af37db3
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) - ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat))) = q11EdgeS004G039082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanH0) + ((q11EdgeS004G039082P01AtanDown * q11EdgeS004G039082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G039082P01AtanUp - q11EdgeS004G039082P01AtanDown)) = q11EdgeS004G039082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6d6e18676d11490c : q11EdgeS004G039082P01AtanShifted.lo = N3.frac (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_089899369ef627b0 : q11EdgeS004G039082P01AtanShifted.hi = N3.frac (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanShifted_exact : atanS q11EdgeS004G039082P01AtanReduced = q11EdgeS004G039082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G039082P01AtanReduced q11EdgeS004G039082P01AtanRatio q11EdgeS004G039082P01AtanIndex q11EdgeS004G039082P01AtanSeries q11EdgeS004G039082P01AtanShifted
    q11EdgeS004G039082P01AtanIndex_exact q11EdgeS004G039082P01AtanRatio_exact q11EdgeS004G039082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G039082P01AtanSeries.lo = N3.frac (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0058e020a2d5f7d0
  have hBridge9 : q11EdgeS004G039082P01AtanSeries.hi = N3.frac (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bd9b348e6af37db3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((643501108793284386802 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (123554442727870930862475721293861773475102189220525644827972716844131250745275760015532784945699319346712903830778909300141012189718155894209663969661657 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G039082P01AtanSeries.lo) = N3.frac (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((643501108793284386803 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (123554442729966330575483241080976868622431417928804303529782734376106352692792856996102414189733484115045927301153947333975379336940663670098156747615527 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G039082P01AtanSeries.hi) = N3.frac (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G039082P01AtanShifted.lo = N3.frac (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d6e18676d11490c
  have hBridge21 : q11EdgeS004G039082P01AtanShifted.hi = N3.frac (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_089899369ef627b0
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G039082P01AtanSeries.lo) = q11EdgeS004G039082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G039082P01AtanSeries.hi) = q11EdgeS004G039082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G039082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_71c98efaace8c065 : q11EdgeS004G039082P01AtanPositive.lo = N3.frac (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c840425b2d35c5df : q11EdgeS004G039082P01AtanPositive.hi = N3.frac (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G039082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G039082P01AtanPositive_exact : atanP q11EdgeS004G039082P01AtanMagnitude = q11EdgeS004G039082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G039082P01AtanMagnitude q11EdgeS004G039082P01AtanReduced q11EdgeS004G039082P01AtanShifted q11EdgeS004G039082P01AtanPositive
    q11EdgeS004G039082P01AtanReduced_exact q11EdgeS004G039082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01AtanMagnitude = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt7 : (1 : Int) * 3774717967675000000000 < (4507701581947060435343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 732983614272060435342 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G039082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G039082P01AtanShifted.lo = N3.frac (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6d6e18676d11490c
  have hBridge24 : q11EdgeS004G039082P01AtanShifted.hi = N3.frac (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_089899369ef627b0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153171487991266219144832243283297377320624568297581452839389882418596262452024757252877322587833442972569340164074783768764074379366131774058516009351025151284904394359 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P01AtanShifted.hi) = N3.frac (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (153171487991066386255722495953484064134509817841928629747752629010446757227076575941937017267693863332988449026634545193239593458174012591329579144751205539482077299081 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P01AtanShifted.lo) = N3.frac (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G039082P01AtanPositive.lo = N3.frac (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71c98efaace8c065
  have hBridge46 : q11EdgeS004G039082P01AtanPositive.hi = N3.frac (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c840425b2d35c5df
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G039082P01AtanShifted.hi) = q11EdgeS004G039082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G039082P01AtanShifted.lo) = q11EdgeS004G039082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G039082P01AtanValue_exact : atanI q11EdgeS004G039082P01AtanArgument = q11EdgeS004G039082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G039082P01AtanArgument q11EdgeS004G039082P01AtanMagnitude q11EdgeS004G039082P01AtanPositive q11EdgeS004G039082P01AtanValue
    q11EdgeS004G039082P01AtanMagnitude_exact q11EdgeS004G039082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01AtanArgument = N3.frac (4507701581947060435343) (3774717967675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3774717967675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3774717967674999999999 rfl
  have hInt7 : (0 : Int) * 3774717967675000000000 ≤ (4507701581947060435343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4507701581947060435343 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G039082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G039082P01AtanPositive.lo = N3.frac (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_71c98efaace8c065
  have hBridge10 : q11EdgeS004G039082P01AtanPositive.hi = N3.frac (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c840425b2d35c5df
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (960606950516 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 136117805364534008167826123264538766770857667990385092002035545296185400065812572218832335455535014524950645680740496439574263387694184684847054935275036313280741113856 rfl
  have hInt13 : (191959864231601045155349750974054355781718407049638350462418092257783554589502002201858879588080119675230462049800466666263841090335934638615430788178060486992103539081 : Int) * 1099511627776 < ((960606950516 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83599637524503288804961450510513071107963587222651822826793712901197209270337962716041396438988416476446860744827880635934258588045722833312071592724963686719258886143 rfl
  have hBridge14 : (rdn q11EdgeS004G039082P01AtanPositive.lo) = N3.frac (960606950516) 1099511627776 := root129_rdn_cert (960606950516 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((960606950518 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 136118948871645317714672637650824955599274308617801551666641200349710319637312458466386455741065451996978323152476620065489206758657122243297567103044085240030480564223 rfl
  have hInt17 : (191959864231800878045558085518312855452697095374166432743449451941998244388594329803786097954900451989485721846713322396795309543655895706721910262656579636385726266999 : Int) * 1099511627776 ≤ (960606950518 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 83598494017391979258114936124226882279546946595235363162188057847672289698838076468487276153457979004419183273091757010019315217082785274861559424955914759969519435776 rfl
  have hBridge18 : (rup q11EdgeS004G039082P01AtanPositive.hi) = N3.frac (960606950518) 1099511627776 := root129_rup_cert (960606950518 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G039082P01AtanValue.lo = N3.frac (240151737629) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G039082P01AtanValue.hi = N3.frac (480303475259) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (960606950516 : Int) * 274877906944 = (240151737629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G039082P01AtanPositive.lo) = q11EdgeS004G039082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (960606950518 : Int) * 549755813888 = (480303475259 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G039082P01AtanPositive.hi) = q11EdgeS004G039082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G039082P01 : EV := ⟨⟨((78002146143 : Rat) / 274877906944), ((4875134163 : Rat) / 17179869184)⟩, ⟨((135843561505 : Rat) / 274877906944), ((1086748494995 : Rat) / 2199023255552)⟩, ⟨((240151737629 : Rat) / 274877906944), ((480303475259 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G039082P01AtU_exact : edge q11EdgeS004G039082P01U q11EdgeS004G039082Y = q11EdgeS004G039082P01 := by
  refine q11Edge082_exact q11EdgeS004G039082P01U q11EdgeS004G039082Y q11EdgeS004G039082P01LogArgument q11EdgeS004G039082P01AtanArgument q11EdgeS004G039082P01LogValue q11EdgeS004G039082P01AtanValue q11EdgeS004G039082P01
    q11EdgeS004G039082P01LogArgument_exact q11EdgeS004G039082P01AtanArgument_exact q11EdgeS004G039082P01LogValue_exact q11EdgeS004G039082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G039082P01U = N3.frac (4507701581947060435343) (3586821054937051722500) := rfl
  have hBridge5 : q11EdgeS004G039082Y = N3.frac (1509887187070000000) (1434728421974820689) := rfl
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
  have hInt17 : 0 < (3586821054937051722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3586821054937051722499 rfl
  have hInt18 : (0 : Int) * 3586821054937051722500 ≤ (4507701581947060435343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4507701581947060435343 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G039082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1434728421974820689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434728421974820688 rfl
  have hInt22 : (0 : Int) * 1434728421974820689 ≤ (1509887187070000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1509887187070000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G039082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G039082P01LogValue.lo = N3.frac (135843561505) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G039082P01LogValue.hi = N3.frac (1086748494995) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (135843561505 : Int) * (274877906944 : Int) = (135843561505 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) = N3.frac (135843561505) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1086748494995 : Int) * (2199023255552 : Int) = (1086748494995 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) = N3.frac (1086748494995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G039082P01AtanValue.lo = N3.frac (240151737629) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G039082P01AtanValue.hi = N3.frac (480303475259) (549755813888) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((135843561505 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-139034345439 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) - (1 : Rat)) = N3.frac (-139034345439) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4507701581947060435343 : Int) * (-139034345439 : Int) * (985937864163766815155069911040000 : Int) = (-626725338880354366778088386450577 : Int) * 3586821054937051722500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) - (1 : Rat))) = N3.frac (-626725338880354366778088386450577) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1509887187070000000 : Int) * (240151737629 : Int) * (3081055825511771297359593472 : Int) = (2832828371864245947320546875 : Int) * 1434728421974820689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.lo) = N3.frac (2832828371864245947320546875) (3081055825511771297359593472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (3081055825511771297359593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (985937864163766815155069911040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-626725338880354366778088386450577 : Int) * 3081055825511771297359593472 + (2832828371864245947320546875 : Int) * 985937864163766815155069911040000) * (985937864163766815155069911040000 : Int) = (279779740116204336364486613549423 : Int) * 985937864163766815155069911040000 * 3081055825511771297359593472 := rfl
  have hBridge57 : ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.lo)) = N3.frac (279779740116204336364486613549423) (985937864163766815155069911040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1086748494995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1112274760557 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) - (1 : Rat)) = N3.frac (-1112274760557) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (3586821054937051722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4507701581947060435343 : Int) * (-1112274760557 : Int) * (7887502913310134521240559288320000 : Int) = (-5013802697722576759571143505166051 : Int) * 3586821054937051722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) - (1 : Rat))) = N3.frac (-5013802697722576759571143505166051) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1434728421974820689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1509887187070000000 : Int) * (480303475259 : Int) * (6162111651023542594719186944 : Int) = (5665656743740287888290078125 : Int) * 1434728421974820689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.hi) = N3.frac (5665656743740287888290078125) (6162111651023542594719186944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (6162111651023542594719186944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (7887502913310134521240559288320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5013802697722576759571143505166051 : Int) * 6162111651023542594719186944 + (5665656743740287888290078125 : Int) * 7887502913310134521240559288320000) * (7887502913310134521240559288320000 : Int) = (2238237934264991737440156494833949 : Int) * 7887502913310134521240559288320000 * 6162111651023542594719186944 := rfl
  have hBridge77 : ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.hi)) = N3.frac (2238237934264991737440156494833949) (7887502913310134521240559288320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (985937864163766815155069911040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (312008584572 : Int) * 985937864163766815155069911040000 ≤ (279779740116204336364486613549423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 236390866348784868991583280693248 rfl
  have hInt80 : (279779740116204336364486613549423 : Int) * 1099511627776 < ((312008584572 : Int)+1) * 985937864163766815155069911040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 749546997814981946163486630346751 rfl
  have hBridge81 : (rdn ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.lo))) = N3.frac (312008584572) 1099511627776 := root129_rdn_cert (312008584572 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (7887502913310134521240559288320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((312008586432 : Int)-1) * 7887502913310134521240559288320000 < (2238237934264991737440156494833949 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1403344285295022970483231030247423 rfl
  have hInt84 : (2238237934264991737440156494833949 : Int) * 1099511627776 ≤ (312008586432 : Int) * 7887502913310134521240559288320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6484158628015111550757328258072576 rfl
  have hBridge85 : (rup ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.hi))) = N3.frac (312008586432) 1099511627776 := root129_rup_cert (312008586432 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G039082P01.g.lo = N3.frac (78002146143) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (312008584572 : Int) * 274877906944 = (78002146143 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.lo))) = q11EdgeS004G039082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G039082P01.g.hi = N3.frac (4875134163) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (312008586432 : Int) * 17179869184 = (4875134163 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G039082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G039082Y * q11EdgeS004G039082P01AtanValue.hi))) = q11EdgeS004G039082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G039082P01.l.lo = N3.frac (135843561505) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (135843561505 : Int) * 274877906944 = (135843561505 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.lo) = q11EdgeS004G039082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G039082P01.l.hi = N3.frac (1086748494995) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1086748494995 : Int) * 2199023255552 = (1086748494995 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G039082P01LogValue.hi) = q11EdgeS004G039082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G039082P01.a.lo = N3.frac (240151737629) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (240151737629 : Int) * 274877906944 = (240151737629 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G039082P01AtanValue.lo = q11EdgeS004G039082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G039082P01.a.hi = N3.frac (480303475259) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (480303475259 : Int) * 549755813888 = (480303475259 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G039082P01AtanValue.hi = q11EdgeS004G039082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G039082P01_exact : edge (q11EdgeS004G039082X - pinnedEdge 1) q11EdgeS004G039082Y = q11EdgeS004G039082P01 := by
  rw [q11EdgeS004G039082P01U_exact]
  exact q11EdgeS004G039082P01AtU_exact

end Li2Lean.P0.Q11Data
end
