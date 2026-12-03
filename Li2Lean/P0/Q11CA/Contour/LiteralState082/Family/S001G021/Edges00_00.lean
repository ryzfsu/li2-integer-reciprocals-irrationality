/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G021.Coordinates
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
def q11EdgeS001G021082P00U : Rat := ((17244065858890471191 : Rat) / 8017826439554045000)
def q11EdgeS001G021082P00LogArgument : Rat := ((298105676399074902965304332698000958481 : Rat) / 64285540814811894020098475862025000000)
def q11EdgeS001G021082P00AtanArgument : Rat := ((5748021952963490397 : Rat) / 288264742000000000)
theorem q11EdgeS001G021082P00U_exact : q11EdgeS001G021082X - pinnedEdge 0 = q11EdgeS001G021082P00U := by
  have hBridge1 : q11EdgeS001G021082X = N3.frac (19248522468778982441) (8017826439554045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19248522468778982441 : Int) * 32 - (8 : Int) * 8017826439554045000) * (8017826439554045000 : Int) = (17244065858890471191 : Int) * 8017826439554045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G021082X - pinnedEdge 0) = N3.frac (17244065858890471191) (8017826439554045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G021082P00U = N3.frac (17244065858890471191) (8017826439554045000) := rfl
  have hInt9 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17244065858890471191 : Int) * 8017826439554045000 = (17244065858890471191 : Int) * 8017826439554045000 := rfl
  have hBridge12 : (q11EdgeS001G021082X - pinnedEdge 0) = q11EdgeS001G021082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G021082P00LogArgument_exact : q11EdgeS001G021082P00U ^ 2 + q11EdgeS001G021082Y ^ 2 = q11EdgeS001G021082P00LogArgument := by
  have hBridge1 : q11EdgeS001G021082P00U = N3.frac (17244065858890471191) (8017826439554045000) := rfl
  have hInt2 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17244065858890471191 : Int) * (17244065858890471191 : Int) * (64285540814811894020098475862025000000 : Int) = (297357807345751963889304332698000958481 : Int) * 8017826439554045000 * 8017826439554045000 := rfl
  have hBridge6 : (q11EdgeS001G021082P00U * q11EdgeS001G021082P00U) = N3.frac (297357807345751963889304332698000958481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00U ^ 2) = (q11EdgeS001G021082P00U * q11EdgeS001G021082P00U) := pow_two q11EdgeS001G021082P00U
  have hBridge8 : (q11EdgeS001G021082P00U ^ 2) = N3.frac (297357807345751963889304332698000958481) (64285540814811894020098475862025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt10 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (172958845200000 : Int) * (172958845200000 : Int) * (2571421632592475760803939034481 : Int) = (29914762132917563040000000000 : Int) * 1603565287910809 * 1603565287910809 := rfl
  have hBridge14 : (q11EdgeS001G021082Y * q11EdgeS001G021082Y) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G021082Y ^ 2) = (q11EdgeS001G021082Y * q11EdgeS001G021082Y) := pow_two q11EdgeS001G021082Y
  have hBridge16 : (q11EdgeS001G021082Y ^ 2) = N3.frac (29914762132917563040000000000) (2571421632592475760803939034481) := hBridge15.trans hBridge14
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2571421632592475760803939034481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((297357807345751963889304332698000958481 : Int) * 2571421632592475760803939034481 + (29914762132917563040000000000 : Int) * 64285540814811894020098475862025000000) * (64285540814811894020098475862025000000 : Int) = (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 * 2571421632592475760803939034481 := rfl
  have hBridge21 : ((q11EdgeS001G021082P00U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G021082P00LogArgument = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := rfl
  have hInt23 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 = (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 := rfl
  have hBridge26 : ((q11EdgeS001G021082P00U ^ 2) + (q11EdgeS001G021082Y ^ 2)) = q11EdgeS001G021082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G021082P00AtanArgument_exact : q11EdgeS001G021082P00U / q11EdgeS001G021082Y = q11EdgeS001G021082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G021082P00U = N3.frac (17244065858890471191) (8017826439554045000) := rfl
  have hBridge2 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
  have hInt3 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (172958845200000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17244065858890471191 : Int) * 1603565287910809 * (288264742000000000 : Int) = (5748021952963490397 : Int) * 8017826439554045000 * (172958845200000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G021082P00U / q11EdgeS001G021082Y) = N3.frac (5748021952963490397) (288264742000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G021082P00AtanArgument = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hInt10 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5748021952963490397 : Int) * 288264742000000000 = (5748021952963490397 : Int) * 288264742000000000 := rfl
  have hBridge13 : (q11EdgeS001G021082P00U / q11EdgeS001G021082Y) = q11EdgeS001G021082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G021082P00LogK : Int := 2
def q11EdgeS001G021082P00LogDown : Rat := ((1274667107689 : Rat) / 1099511627776)
def q11EdgeS001G021082P00LogUp : Rat := ((637333553845 : Rat) / 549755813888)
def q11EdgeS001G021082P00LogY : Rat := ((175155479913 : Rat) / 2374178735465)
theorem q11EdgeS001G021082P00LogK_exact : logRed q11EdgeS001G021082P00LogArgument = q11EdgeS001G021082P00LogK := by
  have hBridge1 : q11EdgeS001G021082P00LogArgument = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := rfl
  have hInt2 : (64285540814811894020098475862025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11969406927561818612169600318331880079 : Int) * 298105676399074902965304332698000958481 + (55504676526178644063200741648293405630 : Int) * 64285540814811894020098475862025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G021082P00LogArgument.num = (298105676399074902965304332698000958481 : Int) ∧ q11EdgeS001G021082P00LogArgument.den = (64285540814811894020098475862025000000 : Nat) := N3.canonical hInt2 (-11969406927561818612169600318331880079) (55504676526178644063200741648293405630) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 298105676399074902965304332698000958481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (298105676399074902965304332698000958481 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 298105676399074902965304332698000958481 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64285540814811894020098475862025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64285540814811894020098475862025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64285540814811894020098475862025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (298105676399074902965304332698000958481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G021082P00LogArgument / pow2z (2 : Int)) = N3.frac (298105676399074902965304332698000958481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (298105676399074902965304332698000958481 : Int) * 3 ≤ (4 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134251623839765595425662615698397124557 rfl
  have hBridge42 : (q11EdgeS001G021082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (257142163259247576080393903448100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257142163259247576080393903448099999999 rfl
  have hInt45 : (2 : Int) * 257142163259247576080393903448100000000 ≤ (298105676399074902965304332698000958481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380032702678729556735125191197802875443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G021082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G021082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G021082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 298105676399074902965304332698000958481 : Int) - (Nat.log2 64285540814811894020098475862025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G021082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G021082P00LogDown_exact : rdn (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK) = q11EdgeS001G021082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogArgument = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298105676399074902965304332698000958481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK) = N3.frac (298105676399074902965304332698000958481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1274667107689 : Int) * 257142163259247576080393903448100000000 ≤ (298105676399074902965304332698000958481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 254603455151339847986144558211602368256 rfl
  have hInt18 : (298105676399074902965304332698000958481 : Int) * 1099511627776 < ((1274667107689 : Int)+1) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2538708107907728094249345236497631743 rfl
  have hBridge19 : (rdn (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK)) = N3.frac (1274667107689) 1099511627776 := root129_rdn_cert (1274667107689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P00LogDown = N3.frac (1274667107689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274667107689 : Int) * 1099511627776 = (1274667107689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK)) = q11EdgeS001G021082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P00LogUp_exact : rup (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK) = q11EdgeS001G021082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G021082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G021082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G021082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogArgument = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := rfl
  have hInt10 : (64285540814811894020098475862025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (257142163259247576080393903448100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (298105676399074902965304332698000958481 : Int) * 1 * (257142163259247576080393903448100000000 : Int) = (298105676399074902965304332698000958481 : Int) * 64285540814811894020098475862025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK) = N3.frac (298105676399074902965304332698000958481) (257142163259247576080393903448100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (257142163259247576080393903448100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1274667107690 : Int)-1) * 257142163259247576080393903448100000000 < (298105676399074902965304332698000958481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254603455151339847986144558211602368255 rfl
  have hInt18 : (298105676399074902965304332698000958481 : Int) * 1099511627776 ≤ (1274667107690 : Int) * 257142163259247576080393903448100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2538708107907728094249345236497631744 rfl
  have hBridge19 : (rup (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK)) = N3.frac (1274667107690) 1099511627776 := root129_rup_cert (1274667107690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G021082P00LogUp = N3.frac (637333553845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1274667107690 : Int) * 549755813888 = (637333553845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G021082P00LogArgument / pow2z q11EdgeS001G021082P00LogK)) = q11EdgeS001G021082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G021082P00LogY_exact : logCoordinate q11EdgeS001G021082P00LogDown = q11EdgeS001G021082P00LogY := by
  have hBridge1 : q11EdgeS001G021082P00LogDown = N3.frac (1274667107689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1274667107689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175155479913 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G021082P00LogDown - (1 : Rat)) = N3.frac (175155479913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1274667107689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374178735465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G021082P00LogDown + (1 : Rat)) = N3.frac (2374178735465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175155479913 : Int) * 1099511627776 * (2374178735465 : Int) = (175155479913 : Int) * 1099511627776 * (2374178735465 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G021082P00LogDown - (1 : Rat)) / (q11EdgeS001G021082P00LogDown + (1 : Rat))) = N3.frac (175155479913) (2374178735465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G021082P00LogDown = ((q11EdgeS001G021082P00LogDown - (1 : Rat)) / (q11EdgeS001G021082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G021082P00LogDown = N3.frac (175155479913) (2374178735465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt23 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175155479913 : Int) * 2374178735465 = (175155479913 : Int) * 2374178735465 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G021082P00LogDown = q11EdgeS001G021082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G021082P00LogH0 : Rat := ((438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868 : Rat) / 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125)
def q11EdgeS001G021082P00LogH1 : Rat := ((77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141 : Rat) / 233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375)
def q11EdgeS001G021082P00LogH2 : Rat := ((2768812010010702977379270045886852857752932936277565990111453825846050507488 : Rat) / 13790219864236136518552800083674574800617141668274889144469018032423868328125)
def q11EdgeS001G021082P00LogH3 : Rat := ((350985429040415427424762505891950939632679777397527 : Rat) / 2446495203621527865618205907513200255965501957798125)
def q11EdgeS001G021082P00LogH4 : Rat := ((62280086326568031054816596 : Rat) / 558035742125484458427856275)
def q11EdgeS001G021082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P00LogP1 : Rat := ((30679442143553346487569 : Rat) / 5636724667934186448766225)
def q11EdgeS001G021082P00LogP2 : Rat := ((941228170239637155550117000776038949471529761 : Rat) / 31772664982097764488548128669002600726824700750625)
def q11EdgeS001G021082P00LogP3 : Rat := ((28876355192749527861016005859233856387352711728208925485014600041009 : Rat) / 179093764470599175565620780307462010397625216471102456421675558862647640625)
def q11EdgeS001G021082P00LogP4 : Rat := ((885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121 : Rat) / 1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625)
def q11EdgeS001G021082P00LogP5 : Rat := ((27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849 : Rat) / 5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625)
def q11EdgeS001G021082P00LogP6 : Rat := ((833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081 : Rat) / 32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625)
theorem q11EdgeS001G021082P00LogH6_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 6 0 = q11EdgeS001G021082P00LogH6 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G021082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G021082P00LogH5_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 5 1 = q11EdgeS001G021082P00LogH5 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5636724667934186448766225 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH6)) = q11EdgeS001G021082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 5 0 q11EdgeS001G021082P00LogH6 q11EdgeS001G021082P00LogH5 q11EdgeS001G021082P00LogH6_exact hBridge32
theorem q11EdgeS001G021082P00LogH4_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 4 2 = q11EdgeS001G021082P00LogH4 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH4 = N3.frac (62280086326568031054816596) (558035742125484458427856275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62003971347276050936428475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (1 : Int) * (62003971347276050936428475 : Int) = (30679442143553346487569 : Int) * 5636724667934186448766225 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH5) = N3.frac (30679442143553346487569) (62003971347276050936428475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62003971347276050936428475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558035742125484458427856275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62003971347276050936428475 + (30679442143553346487569 : Int) * 9) * (558035742125484458427856275 : Int) = (62280086326568031054816596 : Int) * 9 * 62003971347276050936428475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH5)) = N3.frac (62280086326568031054816596) (558035742125484458427856275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558035742125484458427856275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558035742125484458427856275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62280086326568031054816596 : Int) * 558035742125484458427856275 = (62280086326568031054816596 : Int) * 558035742125484458427856275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH5)) = q11EdgeS001G021082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 4 1 q11EdgeS001G021082P00LogH5 q11EdgeS001G021082P00LogH4 q11EdgeS001G021082P00LogH5_exact hBridge32
theorem q11EdgeS001G021082P00LogH3_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 3 3 = q11EdgeS001G021082P00LogH3 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH3 = N3.frac (350985429040415427424762505891950939632679777397527) (2446495203621527865618205907513200255965501957798125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH4 = N3.frac (62280086326568031054816596) (558035742125484458427856275) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558035742125484458427856275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349499314803075409374029415359028607995071708256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (62280086326568031054816596 : Int) * (349499314803075409374029415359028607995071708256875 : Int) = (212302033905716864390441504703190233944009877236 : Int) * 5636724667934186448766225 * 558035742125484458427856275 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH4) = N3.frac (212302033905716864390441504703190233944009877236) (349499314803075409374029415359028607995071708256875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349499314803075409374029415359028607995071708256875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2446495203621527865618205907513200255965501957798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349499314803075409374029415359028607995071708256875 + (212302033905716864390441504703190233944009877236 : Int) * 7) * (2446495203621527865618205907513200255965501957798125 : Int) = (350985429040415427424762505891950939632679777397527 : Int) * 7 * 349499314803075409374029415359028607995071708256875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH4)) = N3.frac (350985429040415427424762505891950939632679777397527) (2446495203621527865618205907513200255965501957798125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2446495203621527865618205907513200255965501957798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2446495203621527865618205907513200255965501957798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350985429040415427424762505891950939632679777397527 : Int) * 2446495203621527865618205907513200255965501957798125 = (350985429040415427424762505891950939632679777397527 : Int) * 2446495203621527865618205907513200255965501957798125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH4)) = q11EdgeS001G021082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 3 2 q11EdgeS001G021082P00LogH4 q11EdgeS001G021082P00LogH3 q11EdgeS001G021082P00LogH4_exact hBridge32
theorem q11EdgeS001G021082P00LogH2_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 2 4 = q11EdgeS001G021082P00LogH2 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH2 = N3.frac (2768812010010702977379270045886852857752932936277565990111453825846050507488) (13790219864236136518552800083674574800617141668274889144469018032423868328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH3 = N3.frac (350985429040415427424762505891950939632679777397527) (2446495203621527865618205907513200255965501957798125) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2446495203621527865618205907513200255965501957798125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (350985429040415427424762505891950939632679777397527 : Int) * (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) = (10768037163475673668710029151937897629504602622588161217650219361276841863 : Int) * 5636724667934186448766225 * 2446495203621527865618205907513200255965501957798125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH3) = N3.frac (10768037163475673668710029151937897629504602622588161217650219361276841863) (13790219864236136518552800083674574800617141668274889144469018032423868328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13790219864236136518552800083674574800617141668274889144469018032423868328125 + (10768037163475673668710029151937897629504602622588161217650219361276841863 : Int) * 5) * (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) = (2768812010010702977379270045886852857752932936277565990111453825846050507488 : Int) * 5 * 13790219864236136518552800083674574800617141668274889144469018032423868328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH3)) = N3.frac (2768812010010702977379270045886852857752932936277565990111453825846050507488) (13790219864236136518552800083674574800617141668274889144469018032423868328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2768812010010702977379270045886852857752932936277565990111453825846050507488 : Int) * 13790219864236136518552800083674574800617141668274889144469018032423868328125 = (2768812010010702977379270045886852857752932936277565990111453825846050507488 : Int) * 13790219864236136518552800083674574800617141668274889144469018032423868328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH3)) = q11EdgeS001G021082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 2 3 q11EdgeS001G021082P00LogH3 q11EdgeS001G021082P00LogH2 q11EdgeS001G021082P00LogH3_exact hBridge32
theorem q11EdgeS001G021082P00LogH1_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 1 5 = q11EdgeS001G021082P00LogH1 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH1 = N3.frac (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141) (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH2 = N3.frac (2768812010010702977379270045886852857752932936277565990111453825846050507488) (13790219864236136518552800083674574800617141668274889144469018032423868328125) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13790219864236136518552800083674574800617141668274889144469018032423868328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (2768812010010702977379270045886852857752932936277565990111453825846050507488 : Int) * (77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125 : Int) = (84945607867499011205743438498988006914429938491519807012786062609940689330901923344833454733416672 : Int) * 5636724667934186448766225 * 13790219864236136518552800083674574800617141668274889144469018032423868328125 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH2) = N3.frac (84945607867499011205743438498988006914429938491519807012786062609940689330901923344833454733416672) (77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125 + (84945607867499011205743438498988006914429938491519807012786062609940689330901923344833454733416672 : Int) * 3) * (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 : Int) = (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141 : Int) * 3 * 77731672484975858349582281196552399893925422329610985836920422912870622141181013085139770759717578125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH2)) = N3.frac (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141) (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141 : Int) * 233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 = (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141 : Int) * 233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH2)) = q11EdgeS001G021082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 1 4 q11EdgeS001G021082P00LogH2 q11EdgeS001G021082P00LogH1 q11EdgeS001G021082P00LogH2_exact hBridge32
theorem q11EdgeS001G021082P00LogH0_exact : hsum (q11EdgeS001G021082P00LogY ^ 2) 0 6 = q11EdgeS001G021082P00LogH0 := by
  have hBridge1 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt2 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge6 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge8 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G021082P00LogH0 = N3.frac (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868) (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G021082P00LogH1 = N3.frac (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141) (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375) := rfl
  have hInt19 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30679442143553346487569 : Int) * (77986509308578355383199511512049363914668712145085545257958781100700444209173718855174271123917828141 : Int) * (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) = (797527533436738049521543654457297660102793279670198665076299417683755270151465875980750523461562927555275459437000444959743 : Int) * 5636724667934186448766225 * 233195017454927575048746843589657199681776266988832957510761268738611866423543039255419312279152734375 := rfl
  have hBridge23 : ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH1) = N3.frac (797527533436738049521543654457297660102793279670198665076299417683755270151465875980750523461562927555275459437000444959743) (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 + (797527533436738049521543654457297660102793279670198665076299417683755270151465875980750523461562927555275459437000444959743 : Int) * 1) * (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) = (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868 : Int) * 1 * 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH1)) = N3.frac (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868) (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868 : Int) * 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 = (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868 : Int) * 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G021082P00LogY ^ 2) * q11EdgeS001G021082P00LogH1)) = q11EdgeS001G021082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 0 5 q11EdgeS001G021082P00LogH1 q11EdgeS001G021082P00LogH0 q11EdgeS001G021082P00LogH1_exact hBridge32
theorem q11EdgeS001G021082P00LogP0_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P00LogP0 := by
  have hBridge1 : q11EdgeS001G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G021082P00LogP1_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P00LogP1 := by
  have hBridge1 : q11EdgeS001G021082P00LogP1 = N3.frac (30679442143553346487569) (5636724667934186448766225) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30679442143553346487569 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 1 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP0 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30679442143553346487569 : Int) * 5636724667934186448766225 = (30679442143553346487569 : Int) * 5636724667934186448766225 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP0 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 0 q11EdgeS001G021082P00LogP0 q11EdgeS001G021082P00LogP1 q11EdgeS001G021082P00LogP0_exact hBridge19
theorem q11EdgeS001G021082P00LogP2_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P00LogP2 := by
  have hBridge1 : q11EdgeS001G021082P00LogP2 = N3.frac (941228170239637155550117000776038949471529761) (31772664982097764488548128669002600726824700750625) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP1 = N3.frac (30679442143553346487569) (5636724667934186448766225) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31772664982097764488548128669002600726824700750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30679442143553346487569 : Int) * (30679442143553346487569 : Int) * (31772664982097764488548128669002600726824700750625 : Int) = (941228170239637155550117000776038949471529761 : Int) * 5636724667934186448766225 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP1 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (941228170239637155550117000776038949471529761) (31772664982097764488548128669002600726824700750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31772664982097764488548128669002600726824700750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31772664982097764488548128669002600726824700750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (941228170239637155550117000776038949471529761 : Int) * 31772664982097764488548128669002600726824700750625 = (941228170239637155550117000776038949471529761 : Int) * 31772664982097764488548128669002600726824700750625 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP1 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 1 q11EdgeS001G021082P00LogP1 q11EdgeS001G021082P00LogP2 q11EdgeS001G021082P00LogP1_exact hBridge19
theorem q11EdgeS001G021082P00LogP3_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P00LogP3 := by
  have hBridge1 : q11EdgeS001G021082P00LogP3 = N3.frac (28876355192749527861016005859233856387352711728208925485014600041009) (179093764470599175565620780307462010397625216471102456421675558862647640625) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP2 = N3.frac (941228170239637155550117000776038949471529761) (31772664982097764488548128669002600726824700750625) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (31772664982097764488548128669002600726824700750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179093764470599175565620780307462010397625216471102456421675558862647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (941228170239637155550117000776038949471529761 : Int) * (30679442143553346487569 : Int) * (179093764470599175565620780307462010397625216471102456421675558862647640625 : Int) = (28876355192749527861016005859233856387352711728208925485014600041009 : Int) * 31772664982097764488548128669002600726824700750625 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP2 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (28876355192749527861016005859233856387352711728208925485014600041009) (179093764470599175565620780307462010397625216471102456421675558862647640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179093764470599175565620780307462010397625216471102456421675558862647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179093764470599175565620780307462010397625216471102456421675558862647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28876355192749527861016005859233856387352711728208925485014600041009 : Int) * 179093764470599175565620780307462010397625216471102456421675558862647640625 = (28876355192749527861016005859233856387352711728208925485014600041009 : Int) * 179093764470599175565620780307462010397625216471102456421675558862647640625 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP2 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 2 q11EdgeS001G021082P00LogP2 q11EdgeS001G021082P00LogP3 q11EdgeS001G021082P00LogP2_exact hBridge19
theorem q11EdgeS001G021082P00LogP4_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P00LogP4 := by
  have hBridge1 : q11EdgeS001G021082P00LogP4 = N3.frac (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121) (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP3 = N3.frac (28876355192749527861016005859233856387352711728208925485014600041009) (179093764470599175565620780307462010397625216471102456421675558862647640625) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (179093764470599175565620780307462010397625216471102456421675558862647640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28876355192749527861016005859233856387352711728208925485014600041009 : Int) * (30679442143553346487569 : Int) * (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 : Int) = (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121 : Int) * 179093764470599175565620780307462010397625216471102456421675558862647640625 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP3 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121) (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121 : Int) * 1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 = (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121 : Int) * 1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP3 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 3 q11EdgeS001G021082P00LogP3 q11EdgeS001G021082P00LogP4 q11EdgeS001G021082P00LogP3_exact hBridge19
theorem q11EdgeS001G021082P00LogP5_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P00LogP5 := by
  have hBridge1 : q11EdgeS001G021082P00LogP5 = N3.frac (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849) (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP4 = N3.frac (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121) (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (885910468452655382822309902172790411788455094677051468982835436160949521519662693508717121 : Int) * (30679442143553346487569 : Int) * (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 : Int) = (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849 : Int) * 1009502240064621537007562093461719479141888601683259556323641856011306781054298871235581438437890625 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP4 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849) (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849 : Int) * 5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 = (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849 : Int) * 5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP4 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 4 q11EdgeS001G021082P00LogP4 q11EdgeS001G021082P00LogP5 q11EdgeS001G021082P00LogP4_exact hBridge19
theorem q11EdgeS001G021082P00LogP6_exact : (q11EdgeS001G021082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P00LogP6 := by
  have hBridge1 : q11EdgeS001G021082P00LogP6 = N3.frac (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081) (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625) := rfl
  have hBridge2 : q11EdgeS001G021082P00LogP5 = N3.frac (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849) (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625) := rfl
  have hBridge3 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hInt4 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge8 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge10 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge9.trans hBridge8
  have hInt11 : (5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27179238961261482998033456931782039669747574808184930570596488602541104619156032589869045110495724698388563968849 : Int) * (30679442143553346487569 : Int) * (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 : Int) = (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081 : Int) * 5690286178907071204337496555764743226737542483328843870816612544861389641108547324637551358093507381187053974248322744140625 * 5636724667934186448766225 := rfl
  have hBridge15 : (q11EdgeS001G021082P00LogP5 * (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081) (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081 : Int) * 32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 = (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081 : Int) * 32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 := rfl
  have hBridge19 : (q11EdgeS001G021082P00LogP5 * (q11EdgeS001G021082P00LogY ^ 2)) = q11EdgeS001G021082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00LogY ^ 2) 5 q11EdgeS001G021082P00LogP5 q11EdgeS001G021082P00LogP6 q11EdgeS001G021082P00LogP5_exact hBridge19
def q11EdgeS001G021082P00LogPositive : QI := ⟨((843387709775 : Rat) / 549755813888), ((52711731861 : Rat) / 34359738368)⟩
theorem q11EdgeS001G021082P00LogPositive_exact : logPos q11EdgeS001G021082P00LogArgument q11EdgeS001G021082P00LogK = q11EdgeS001G021082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G021082P00LogArgument q11EdgeS001G021082P00LogK q11EdgeS001G021082P00LogDown q11EdgeS001G021082P00LogUp q11EdgeS001G021082P00LogY q11EdgeS001G021082P00LogH0 q11EdgeS001G021082P00LogP6 q11EdgeS001G021082P00LogPositive
    q11EdgeS001G021082P00LogDown_exact q11EdgeS001G021082P00LogUp_exact q11EdgeS001G021082P00LogY_exact q11EdgeS001G021082P00LogH0_exact q11EdgeS001G021082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00LogDown = N3.frac (1274667107689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G021082P00LogUp = N3.frac (637333553845) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G021082P00LogY = N3.frac (175155479913) (2374178735465) := rfl
  have hBridge7 : q11EdgeS001G021082P00LogH0 = N3.frac (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868) (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125) := rfl
  have hBridge8 : q11EdgeS001G021082P00LogP6 = N3.frac (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081) (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1274667107689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1274667107688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G021082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374178735465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374178735464 rfl
  have hInt15 : (0 : Int) * 2374178735465 ≤ (175155479913 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175155479913 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G021082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175155479913 : Int) * (438949563309281220783508778448342526118893564495991176717955465372010757635509609873072205096661631278958431476557851743787868 : Int) * (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) = (76884421419038928673413989965167826641761539585862552522647081781395797331446414847641365099406932580839416044054215731491467936007095484 : Int) * 2374178735465 * 438152035775844482733987234793885228458790771216320978052879165954327002365358143997091454573200068351403156017120851298828125 := rfl
  have hBridge21 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0) = N3.frac (76884421419038928673413989965167826641761539585862552522647081781395797331446414847641365099406932580839416044054215731491467936007095484) (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (76884421419038928673413989965167826641761539585862552522647081781395797331446414847641365099406932580839416044054215731491467936007095484 : Int) * (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) = (153768842838077857346827979930335653283523079171725105045294163562791594662892829695282730198813865161678832088108431462982935872014190968 : Int) * 1 * 1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) = N3.frac (153768842838077857346827979930335653283523079171725105045294163562791594662892829695282730198813865161678832088108431462982935872014190968) (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76150777409463017833325667976617378878621819988981622896908018095892474817736370115943632374902788858922278279934934141914542290826386854761013097072623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175155479913 : Int) * (833843889217832622346558182391219209062099976037407341554052149324054439900128612859265169480871958378640896373401863589927464481738081 : Int) * (76150777409463017833325667976617378878621819988981622896908018095892474817736370115943632374902788858922278279934934141914542290826386854761013097072623291015625 : Int) = (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 2374178735465 * 32074576472250451596151293126802867929258277347798974338880806725915224613527587117678949460046476812538996379354017264211965180021639375879150390625 := rfl
  have hBridge31 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) = N3.frac (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953) (76150777409463017833325667976617378878621819988981622896908018095892474817736370115943632374902788858922278279934934141914542290826386854761013097072623291015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374178735465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175155479913 : Int) * (175155479913 : Int) * (5636724667934186448766225 : Int) = (30679442143553346487569 : Int) * 2374178735465 * 2374178735465 := rfl
  have hBridge36 : (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) = N3.frac (30679442143553346487569) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G021082P00LogY ^ 2) = (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogY) := pow_two q11EdgeS001G021082P00LogY
  have hBridge38 : (q11EdgeS001G021082P00LogY ^ 2) = N3.frac (30679442143553346487569) (5636724667934186448766225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5636724667934186448766225 - (30679442143553346487569 : Int) * 1) * (5636724667934186448766225 : Int) = (5606045225790633102278656 : Int) * 1 * 5636724667934186448766225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2)) = N3.frac (5606045225790633102278656) (5636724667934186448766225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76150777409463017833325667976617378878621819988981622896908018095892474817736370115943632374902788858922278279934934141914542290826386854761013097072623291015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5636724667934186448766225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75736305618245219841354076753061416653233990963426124233544346486602159717577785398873357227827524396401174194516076025002126655199495995706604676710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5606045225790633102278656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 5636724667934186448766225 * (75736305618245219841354076753061416653233990963426124233544346486602159717577785398873357227827524396401174194516076025002126655199495995706604676710400000000000 : Int) = (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 76150777409463017833325667976617378878621819988981622896908018095892474817736370115943632374902788858922278279934934141914542290826386854761013097072623291015625 * (5606045225790633102278656 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))) = N3.frac (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953) (75736305618245219841354076753061416653233990963426124233544346486602159717577785398873357227827524396401174194516076025002126655199495995706604676710400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75736305618245219841354076753061416653233990963426124233544346486602159717577785398873357227827524396401174194516076025002126655199495995706604676710400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * (37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 : Int) = (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 1 * 75736305618245219841354076753061416653233990963426124233544346486602159717577785398873357227827524396401174194516076025002126655199495995706604676710400000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2)))) = N3.frac (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953) (37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G021082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G021082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G021082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G021082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637333553845 : Int) * 1099511627776 - (1274667107689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1274667107689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1274667107689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1274667107689 : Int) = (1 : Int) * 1099511627776 * (1274667107689 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) / q11EdgeS001G021082P00LogDown) = N3.frac (1) (1274667107689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((153768842838077857346827979930335653283523079171725105045294163562791594662892829695282730198813865161678832088108431462982935872014190968 : Int) * 37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 - (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125) * (2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000 : Int) = (431017543633867032772995065928493079354580104754122219620856359825247743368465065994954281047863831131365279554904146563090048686772209446282867612355156521834123 : Int) * 1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 * 37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) = N3.frac (431017543633867032772995065928493079354580104754122219620856359825247743368465065994954281047863831131365279554904146563090048686772209446282867612355156521834123) (2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G021082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((431017543633867032772995065928493079354580104754122219620856359825247743368465065994954281047863831131365279554904146563090048686772209446282867612355156521834123 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000) * (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Int) = (43683992772880562057419906900085802122018331767212813577534562246446056778714218410003086359134466402813823106397073823267300485203100827749835866415147794022589306553139 : Int) * 2915847766302440963892131954992864541149508652091905782991457339734183149126744737856624253271359689261445206488868926962581876225180595834704280053350400000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogK : Rat) * L2.lo)) = N3.frac (43683992772880562057419906900085802122018331767212813577534562246446056778714218410003086359134466402813823106397073823267300485203100827749835866415147794022589306553139) (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((153768842838077857346827979930335653283523079171725105045294163562791594662892829695282730198813865161678832088108431462982935872014190968 : Int) * 37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 + (146052326588471879164818686640510986480456399922417882950169511444683893975645442975787573888947408943515007572971704665502306074158095401922666953 : Int) * 1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125) * (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) = (86203508726777904966257938119576892286464548689208041981288882435844413894645509462925306089216420483548835491176289574851257265858139360283657591809410522508977 : Int) * 1040251246239709894209874839080398481616634504069377059643136676127887962420890062236853970256557629556985912211138088626736060648876953125 * 37868152809122609920677038376530708326616995481713062116772173243301079858788892699436678613913762198200587097258038012501063327599747997853302338355200000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) = N3.frac (86203508726777904966257938119576892286464548689208041981288882435844413894645509462925306089216420483548835491176289574851257265858139360283657591809410522508977) (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1274667107689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((86203508726777904966257938119576892286464548689208041981288882435844413894645509462925306089216420483548835491176289574851257265858139360283657591809410522508977 : Int) * 1274667107689 + (1 : Int) * 583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000) * (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) = (86203508727235412302677552529525977183140754686590851827516149342597429032419837548649445589199134586146433878221311010886284735947537727690843414816130522508977 : Int) * 583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 * 1274667107689 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) / q11EdgeS001G021082P00LogDown)) = N3.frac (86203508727235412302677552529525977183140754686590851827516149342597429032419837548649445589199134586146433878221311010886284735947537727690843414816130522508977) (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G021082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((86203508727235412302677552529525977183140754686590851827516149342597429032419837548649445589199134586146433878221311010886284735947537727690843414816130522508977 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000) * (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Int) = (43683992772903120931894754480669217048667823296400487099009400178007806909179228531367942933317916903547027582400444212621443702058015056715622128272333900295833159679181 : Int) * 583169553260488192778426390998572908229901730418381156598291467946836629825348947571324850654271937852289041297773785392516375245036119166940856010670080000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) / q11EdgeS001G021082P00LogDown)) + ((q11EdgeS001G021082P00LogK : Rat) * L2.hi)) = N3.frac (43683992772903120931894754480669217048667823296400487099009400178007806909179228531367942933317916903547027582400444212621443702058015056715622128272333900295833159679181) (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1686775419550 : Int) * 28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 ≤ (43683992772880562057419906900085802122018331767212813577534562246446056778714218410003086359134466402813823106397073823267300485203100827749835866415147794022589306553139 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12483208349001671031483980815558823396974466125732509785850069459289787650988807992955669959222178761431279954852195518710662870915118185950177672592731362572925732388864 rfl
  have hInt114 : (43683992772880562057419906900085802122018331767212813577534562246446056778714218410003086359134466402813823106397073823267300485203100827749835866415147794022589306553139 : Int) * 1099511627776 < ((1686775419550 : Int)+1) * 28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15991867493795604006525120307418369387688704304852507626175881124051844664702058587675426264130943204012520889765665096158300764096411070248106312303268637427074267611135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogK : Rat) * L2.lo))) = N3.frac (1686775419550) 1099511627776 := root129_rdn_cert (1686775419550 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1686775419552 : Int)-1) * 28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 < (43683992772903120931894754480669217048667823296400487099009400178007806909179228531367942933317916903547027582400444212621443702058015056715622128272333900295833159679181 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8811877300838516490240757441779703672173624286400638731072890682911801689486708093545131837356991699102386771247244597817402350939210716044770239162405348973631248531455 rfl
  have hInt118 : (43683992772903120931894754480669217048667823296400487099009400178007806909179228531367942933317916903547027582400444212621443702058015056715622128272333900295833159679181 : Int) * 1099511627776 ≤ (1686775419552 : Int) * 28475075842797275038009101122977192784663170430585017412025950583341632315690866580631096223353121965443800844617860614868963635011529256198283984896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19663198541958758547768343681197489112489546144184378680953059900429830626204158487085964385996130266341414073370616017051561284072318540153513745733594651026368751468544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) / q11EdgeS001G021082P00LogDown)) + ((q11EdgeS001G021082P00LogK : Rat) * L2.hi))) = N3.frac (1686775419552) 1099511627776 := root129_rup_cert (1686775419552 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G021082P00LogPositive.lo = N3.frac (843387709775) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G021082P00LogPositive.hi = N3.frac (52711731861) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1686775419550 : Int) * 549755813888 = (843387709775 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogK : Rat) * L2.lo))) = q11EdgeS001G021082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1686775419552 : Int) * 34359738368 = (52711731861 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G021082P00LogY * q11EdgeS001G021082P00LogP6) / ((1 : Rat) - (q11EdgeS001G021082P00LogY ^ 2))))) + ((q11EdgeS001G021082P00LogUp - q11EdgeS001G021082P00LogDown) / q11EdgeS001G021082P00LogDown)) + ((q11EdgeS001G021082P00LogK : Rat) * L2.hi))) = q11EdgeS001G021082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G021082P00LogValue : QI := ⟨((843387709775 : Rat) / 549755813888), ((52711731861 : Rat) / 34359738368)⟩
theorem q11EdgeS001G021082P00LogValue_exact : logI q11EdgeS001G021082P00LogArgument = q11EdgeS001G021082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G021082P00LogArgument q11EdgeS001G021082P00LogK q11EdgeS001G021082P00LogPositive q11EdgeS001G021082P00LogValue q11EdgeS001G021082P00LogK_exact q11EdgeS001G021082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00LogArgument = N3.frac (298105676399074902965304332698000958481) (64285540814811894020098475862025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64285540814811894020098475862025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64285540814811894020098475862024999999 rfl
  have hInt7 : (0 : Int) * 64285540814811894020098475862025000000 < (298105676399074902965304332698000958481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298105676399074902965304332698000958480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G021082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P00LogPositive.lo = N3.frac (843387709775) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G021082P00LogPositive.hi = N3.frac (52711731861) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G021082P00LogValue.lo = N3.frac (843387709775) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G021082P00LogValue.hi = N3.frac (52711731861) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (843387709775 : Int) * 549755813888 = (843387709775 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G021082P00LogPositive.lo = q11EdgeS001G021082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (52711731861 : Int) * 34359738368 = (52711731861 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G021082P00LogPositive.hi = q11EdgeS001G021082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G021082P00AtanMagnitude : Rat := ((5748021952963490397 : Rat) / 288264742000000000)
def q11EdgeS001G021082P00AtanReduced : Rat := ((288264742000000000 : Rat) / 5748021952963490397)
def q11EdgeS001G021082P00AtanRatio : Rat := ((288264742000000000 : Rat) / 5748021952963490397)
def q11EdgeS001G021082P00AtanDown : Rat := ((27570391893 : Rat) / 549755813888)
def q11EdgeS001G021082P00AtanUp : Rat := ((55140783787 : Rat) / 1099511627776)
def q11EdgeS001G021082P00AtanIndex : Nat := 0
theorem q11EdgeS001G021082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G021082P00AtanArgument = q11EdgeS001G021082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G021082P00AtanArgument = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (0 : Int) * 288264742000000000 ≤ (5748021952963490397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5748021952963490397 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G021082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G021082P00AtanMagnitude = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5748021952963490397 : Int) * 288264742000000000 = (5748021952963490397 : Int) * 288264742000000000 := rfl
  have hBridge11 : q11EdgeS001G021082P00AtanArgument = q11EdgeS001G021082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G021082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G021082P00AtanMagnitude = q11EdgeS001G021082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G021082P00AtanMagnitude = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt5 : (1 : Int) * 288264742000000000 < (5748021952963490397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5459757210963490396 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (288264742000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 288264742000000000 * (5748021952963490397 : Int) = (288264742000000000 : Int) * 1 * (5748021952963490397 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G021082P00AtanMagnitude) = N3.frac (288264742000000000) (5748021952963490397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G021082P00AtanReduced = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hInt14 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (288264742000000000 : Int) * 5748021952963490397 = (288264742000000000 : Int) * 5748021952963490397 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G021082P00AtanMagnitude) = q11EdgeS001G021082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G021082P00AtanIndex_exact : atIdx q11EdgeS001G021082P00AtanReduced = q11EdgeS001G021082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G021082P00AtanReduced = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5748021952963490397 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5748021952963490396 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (288264742000000000 : Int) * 8 < (1 : Int) * 5748021952963490397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3441904016963490396 rfl
  have hBridge13 : q11EdgeS001G021082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G021082P00AtanIndex]
theorem q11EdgeS001G021082P00AtanRatio_exact : (q11EdgeS001G021082P00AtanReduced - (q11EdgeS001G021082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G021082P00AtanReduced * ((q11EdgeS001G021082P00AtanIndex : Rat) / 4)) = q11EdgeS001G021082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G021082P00AtanReduced = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G021082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G021082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G021082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((288264742000000000 : Int) * 1 - (0 : Int) * 5748021952963490397) * (5748021952963490397 : Int) = (288264742000000000 : Int) * 5748021952963490397 * 1 := rfl
  have hBridge16 : (q11EdgeS001G021082P00AtanReduced - ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (288264742000000000) (5748021952963490397) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (288264742000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5748021952963490397 * 1 := rfl
  have hBridge22 : (q11EdgeS001G021082P00AtanReduced * ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G021082P00AtanReduced * ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (288264742000000000 : Int) * 1 * (5748021952963490397 : Int) = (288264742000000000 : Int) * 5748021952963490397 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P00AtanReduced - ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P00AtanReduced * ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (288264742000000000) (5748021952963490397) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G021082P00AtanRatio = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hInt35 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5748021952963490397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (288264742000000000 : Int) * 5748021952963490397 = (288264742000000000 : Int) * 5748021952963490397 := rfl
  have hBridge38 : ((q11EdgeS001G021082P00AtanReduced - ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G021082P00AtanReduced * ((q11EdgeS001G021082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G021082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G021082P00AtanDown_exact : rdn q11EdgeS001G021082P00AtanRatio = q11EdgeS001G021082P00AtanDown := by
  have hBridge1 : q11EdgeS001G021082P00AtanRatio = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hInt2 : 0 < (5748021952963490397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55140783786 : Int) * 5748021952963490397 ≤ (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1307387859135696958 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 < ((55140783786 : Int)+1) * 5748021952963490397 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4440634093827793438 rfl
  have hBridge5 : (rdn q11EdgeS001G021082P00AtanRatio) = N3.frac (55140783786) 1099511627776 := root129_rdn_cert (55140783786 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55140783786 : Int) * 549755813888 = (27570391893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G021082P00AtanRatio) = q11EdgeS001G021082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G021082P00AtanUp_exact : rup q11EdgeS001G021082P00AtanRatio = q11EdgeS001G021082P00AtanUp := by
  have hBridge1 : q11EdgeS001G021082P00AtanRatio = N3.frac (288264742000000000) (5748021952963490397) := rfl
  have hInt2 : 0 < (5748021952963490397 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55140783787 : Int)-1) * 5748021952963490397 < (288264742000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1307387859135696957 rfl
  have hInt4 : (288264742000000000 : Int) * 1099511627776 ≤ (55140783787 : Int) * 5748021952963490397 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4440634093827793439 rfl
  have hBridge5 : (rup q11EdgeS001G021082P00AtanRatio) = N3.frac (55140783787) 1099511627776 := root129_rup_cert (55140783787 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G021082P00AtanUp = N3.frac (55140783787) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55140783787 : Int) * 1099511627776 = (55140783787 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G021082P00AtanRatio) = q11EdgeS001G021082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G021082P00AtanH0 : Rat := ((88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223 : Rat) / (35 * 2 ^ 390))
def q11EdgeS001G021082P00AtanH1 : Rat := ((291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699 : Rat) / (105 * 2 ^ 312))
def q11EdgeS001G021082P00AtanH2 : Rat := ((192902410999712804994171515266505605491734315356011092467200458989992463 : Rat) / (35 * 2 ^ 234))
def q11EdgeS001G021082P00AtanH3 : Rat := ((91165537909711926230555620169525785199050035685 : Rat) / (7 * 2 ^ 156))
def q11EdgeS001G021082P00AtanH4 : Rat := ((301609533214366166302813 : Rat) / (9 * 2 ^ 78))
def q11EdgeS001G021082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G021082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G021082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G021082P00AtanP1 : Rat := ((760126509133600123449 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G021082P00AtanP2 : Rat := ((577792309887633071896363812067588039655601 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G021082P00AtanP3 : Rat := ((439195251519125833142399675984637066460011548456573201044287849 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G021082P00AtanP4 : Rat := ((333843953365286606099418581681322883267894679134498085708513502126511093342690671201 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G021082P00AtanP5 : Rat := ((253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G021082P00AtanP6 : Rat := ((192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G021082P00AtanH6_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 6 0 = q11EdgeS001G021082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G021082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G021082P00AtanH5_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 5 1 = q11EdgeS001G021082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-760126509133600123449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH6)) = q11EdgeS001G021082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 5 0 q11EdgeS001G021082P00AtanH6 q11EdgeS001G021082P00AtanH5 q11EdgeS001G021082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_feb042a3b025bd8d : q11EdgeS001G021082P00AtanH4 = N3.frac (301609533214366166302813) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanH4_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 4 2 = q11EdgeS001G021082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH4 = N3.frac (301609533214366166302813) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_feb042a3b025bd8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-760126509133600123449 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-69102409921236374859 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH5) = N3.frac (-69102409921236374859) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-69102409921236374859 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (301609533214366166302813 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH5)) = N3.frac (301609533214366166302813) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (301609533214366166302813 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (301609533214366166302813 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH5)) = q11EdgeS001G021082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 4 1 q11EdgeS001G021082P00AtanH5 q11EdgeS001G021082P00AtanH4 q11EdgeS001G021082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4b6f03c31d8ec1de : q11EdgeS001G021082P00AtanH3 = N3.frac (91165537909711926230555620169525785199050035685) (((7 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanH3_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 3 3 = q11EdgeS001G021082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH3 = N3.frac (91165537909711926230555620169525785199050035685) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b6f03c31d8ec1de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH4 = N3.frac (301609533214366166302813) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_feb042a3b025bd8d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-760126509133600123449 : Int) * (301609533214366166302813 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (-25473489067072308167811696463129075635106893 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH4) = N3.frac (-25473489067072308167811696463129075635106893) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 156 : Nat) : Int) + (-25473489067072308167811696463129075635106893 : Int) * 7) * (((7 * 2 ^ 156 : Nat) : Int) : Int) = (91165537909711926230555620169525785199050035685 : Int) * 7 * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH4)) = N3.frac (91165537909711926230555620169525785199050035685) (((7 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (91165537909711926230555620169525785199050035685 : Int) * ((7 * 2 ^ 156 : Nat) : Int) = (91165537909711926230555620169525785199050035685 : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH4)) = q11EdgeS001G021082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 3 2 q11EdgeS001G021082P00AtanH4 q11EdgeS001G021082P00AtanH3 q11EdgeS001G021082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_771655d42fc1ca37 : q11EdgeS001G021082P00AtanH2 = N3.frac (192902410999712804994171515266505605491734315356011092467200458989992463) (((35 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanH2_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 2 4 = q11EdgeS001G021082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH2 = N3.frac (192902410999712804994171515266505605491734315356011092467200458989992463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_771655d42fc1ca37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH3 = N3.frac (91165537909711926230555620169525785199050035685) (((7 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4b6f03c31d8ec1de
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-760126509133600123449 : Int) * (91165537909711926230555620169525785199050035685 : Int) * (((7 * 2 ^ 234 : Nat) : Int) : Int) = (-69297342084596210800329775450221435379347172951946215470043855277565 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((7 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH3) = N3.frac (-69297342084596210800329775450221435379347172951946215470043855277565) (((7 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 234 : Nat) : Int) + (-69297342084596210800329775450221435379347172951946215470043855277565 : Int) * 5) * (((35 * 2 ^ 234 : Nat) : Int) : Int) = (192902410999712804994171515266505605491734315356011092467200458989992463 : Int) * 5 * ((7 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH3)) = N3.frac (192902410999712804994171515266505605491734315356011092467200458989992463) (((35 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (192902410999712804994171515266505605491734315356011092467200458989992463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) = (192902410999712804994171515266505605491734315356011092467200458989992463 : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH3)) = q11EdgeS001G021082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 2 3 q11EdgeS001G021082P00AtanH3 q11EdgeS001G021082P00AtanH2 q11EdgeS001G021082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66784dcb81c34c31 : q11EdgeS001G021082P00AtanH1 = N3.frac (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699) (((105 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanH1_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 1 5 = q11EdgeS001G021082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH1 = N3.frac (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66784dcb81c34c31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH2 = N3.frac (192902410999712804994171515266505605491734315356011092467200458989992463) (((35 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_771655d42fc1ca37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-760126509133600123449 : Int) * (192902410999712804994171515266505605491734315356011092467200458989992463 : Int) * (((35 * 2 ^ 312 : Nat) : Int) : Int) = (-146630236276666680385988725497536488696447770515616000763041860233091972140994121912379564887 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((35 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH2) = N3.frac (-146630236276666680385988725497536488696447770515616000763041860233091972140994121912379564887) (((35 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 312 : Nat) : Int) + (-146630236276666680385988725497536488696447770515616000763041860233091972140994121912379564887 : Int) * 3) * (((105 * 2 ^ 312 : Nat) : Int) : Int) = (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699 : Int) * 3 * ((35 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH2)) = N3.frac (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699) (((105 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699 : Int) * ((105 * 2 ^ 312 : Nat) : Int) = (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699 : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH2)) = q11EdgeS001G021082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 1 4 q11EdgeS001G021082P00AtanH2 q11EdgeS001G021082P00AtanH1 q11EdgeS001G021082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e5344e9e2046da27 : q11EdgeS001G021082P00AtanH0 = N3.frac (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223) (((35 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanH0_exact : hsum (-q11EdgeS001G021082P00AtanDown ^ 2) 0 6 = q11EdgeS001G021082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge8 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (-760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G021082P00AtanH0 = N3.frac (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5344e9e2046da27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G021082P00AtanH1 = N3.frac (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699) (((105 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_66784dcb81c34c31
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-760126509133600123449 : Int) * (291589586858481925286286407713875843702249165604401772888907969238744827217648967832714709128699 : Int) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (-73881658252815515902733268660227391556721617429305437461053927011826353035951965525407601712315505900727771209587617 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((105 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH1) = N3.frac (-73881658252815515902733268660227391556721617429305437461053927011826353035951965525407601712315505900727771209587617) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 390 : Nat) : Int) + (-73881658252815515902733268660227391556721617429305437461053927011826353035951965525407601712315505900727771209587617 : Int) * 1) * (((35 * 2 ^ 390 : Nat) : Int) : Int) = (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223 : Int) * 1 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH1)) = N3.frac (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223) (((35 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223 : Int) * ((35 * 2 ^ 390 : Nat) : Int) = (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223 : Int) * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G021082P00AtanDown ^ 2)) * q11EdgeS001G021082P00AtanH1)) = q11EdgeS001G021082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G021082P00AtanDown ^ 2) 0 5 q11EdgeS001G021082P00AtanH1 q11EdgeS001G021082P00AtanH0 q11EdgeS001G021082P00AtanH1_exact hBridge33
theorem q11EdgeS001G021082P00AtanP0_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G021082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G021082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6b0491cf1d01a1af : q11EdgeS001G021082P00AtanP1 = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP1_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G021082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP1 = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b0491cf1d01a1af
  have hBridge2 : q11EdgeS001G021082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP0 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (760126509133600123449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (760126509133600123449 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP0 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 0 q11EdgeS001G021082P00AtanP0 q11EdgeS001G021082P00AtanP1 q11EdgeS001G021082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c382ba3cd8082fb3 : q11EdgeS001G021082P00AtanP2 = N3.frac (577792309887633071896363812067588039655601) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP2_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G021082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP2 = N3.frac (577792309887633071896363812067588039655601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c382ba3cd8082fb3
  have hBridge2 : q11EdgeS001G021082P00AtanP1 = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6b0491cf1d01a1af
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (760126509133600123449 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (577792309887633071896363812067588039655601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP1 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (577792309887633071896363812067588039655601) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (577792309887633071896363812067588039655601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (577792309887633071896363812067588039655601 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP1 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 1 q11EdgeS001G021082P00AtanP1 q11EdgeS001G021082P00AtanP2 q11EdgeS001G021082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b627e693172a8b4d : q11EdgeS001G021082P00AtanP3 = N3.frac (439195251519125833142399675984637066460011548456573201044287849) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP3_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G021082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP3 = N3.frac (439195251519125833142399675984637066460011548456573201044287849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b627e693172a8b4d
  have hBridge2 : q11EdgeS001G021082P00AtanP2 = N3.frac (577792309887633071896363812067588039655601) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c382ba3cd8082fb3
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (577792309887633071896363812067588039655601 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (439195251519125833142399675984637066460011548456573201044287849 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP2 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (439195251519125833142399675984637066460011548456573201044287849) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (439195251519125833142399675984637066460011548456573201044287849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (439195251519125833142399675984637066460011548456573201044287849 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP2 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 2 q11EdgeS001G021082P00AtanP2 q11EdgeS001G021082P00AtanP3 q11EdgeS001G021082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_333b54d98c2fce7f : q11EdgeS001G021082P00AtanP4 = N3.frac (333843953365286606099418581681322883267894679134498085708513502126511093342690671201) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP4_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G021082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP4 = N3.frac (333843953365286606099418581681322883267894679134498085708513502126511093342690671201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_333b54d98c2fce7f
  have hBridge2 : q11EdgeS001G021082P00AtanP3 = N3.frac (439195251519125833142399675984637066460011548456573201044287849) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b627e693172a8b4d
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (439195251519125833142399675984637066460011548456573201044287849 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (333843953365286606099418581681322883267894679134498085708513502126511093342690671201 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP3 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (333843953365286606099418581681322883267894679134498085708513502126511093342690671201) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (333843953365286606099418581681322883267894679134498085708513502126511093342690671201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (333843953365286606099418581681322883267894679134498085708513502126511093342690671201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP3 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 3 q11EdgeS001G021082P00AtanP3 q11EdgeS001G021082P00AtanP4 q11EdgeS001G021082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_154740d025b56ffb : q11EdgeS001G021082P00AtanP5 = N3.frac (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP5_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G021082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP5 = N3.frac (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_154740d025b56ffb
  have hBridge2 : q11EdgeS001G021082P00AtanP4 = N3.frac (333843953365286606099418581681322883267894679134498085708513502126511093342690671201) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_333b54d98c2fce7f
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (333843953365286606099418581681322883267894679134498085708513502126511093342690671201 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP4 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP4 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 4 q11EdgeS001G021082P00AtanP4 q11EdgeS001G021082P00AtanP5 q11EdgeS001G021082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cc8bd310f78684e1 : q11EdgeS001G021082P00AtanP6 = N3.frac (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanP6_exact : (q11EdgeS001G021082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G021082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G021082P00AtanP6 = N3.frac (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc8bd310f78684e1
  have hBridge2 : q11EdgeS001G021082P00AtanP5 = N3.frac (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_154740d025b56ffb
  have hBridge3 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (27570391893 : Int) * (27570391893 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (760126509133600123449 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G021082P00AtanDown ^ 2) = (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanDown) := pow_two q11EdgeS001G021082P00AtanDown
  have hBridge10 : (q11EdgeS001G021082P00AtanDown ^ 2) = N3.frac (760126509133600123449) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (253763638866915703061113642989303872639988521412400517027494348676100540246737806653134403043274269092249 : Int) * (760126509133600123449 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G021082P00AtanP5 * (q11EdgeS001G021082P00AtanDown ^ 2)) = N3.frac (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G021082P00AtanP5 * (q11EdgeS001G021082P00AtanDown ^ 2)) = q11EdgeS001G021082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G021082P00AtanDown ^ 2) 5 q11EdgeS001G021082P00AtanP5 q11EdgeS001G021082P00AtanP6 q11EdgeS001G021082P00AtanP5_exact hBridge19
def q11EdgeS001G021082P00AtanSeries : QI := ⟨((9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Rat) / (455 * 2 ^ 507)), ((9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G021082P00AtanShifted : QI := ⟨((9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Rat) / (455 * 2 ^ 507)), ((9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Rat) / (455 * 2 ^ 507))⟩
def q11EdgeS001G021082P00AtanPositive : QI := ⟨((5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Rat) / (8678436279296875 * 2 ^ 507)), ((5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Rat) / (8678436279296875 * 2 ^ 507))⟩
def q11EdgeS001G021082P00AtanValue : QI := ⟨((1672014199991 : Rat) / 1099511627776), ((1672014199993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dab489ebeb3f83bd : q11EdgeS001G021082P00AtanSeries.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fefdbb504068ff0b : q11EdgeS001G021082P00AtanSeries.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanSeries_exact : atser q11EdgeS001G021082P00AtanRatio = q11EdgeS001G021082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G021082P00AtanRatio q11EdgeS001G021082P00AtanDown q11EdgeS001G021082P00AtanUp q11EdgeS001G021082P00AtanH0 q11EdgeS001G021082P00AtanP6 q11EdgeS001G021082P00AtanSeries
    q11EdgeS001G021082P00AtanDown_exact q11EdgeS001G021082P00AtanUp_exact q11EdgeS001G021082P00AtanH0_exact q11EdgeS001G021082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00AtanDown = N3.frac (27570391893) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G021082P00AtanUp = N3.frac (55140783787) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G021082P00AtanH0 = N3.frac (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223) (((35 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e5344e9e2046da27
  have hBridge7 : q11EdgeS001G021082P00AtanP6 = N3.frac (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cc8bd310f78684e1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (27570391893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27570391893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G021082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (27570391893 : Int) * (88186612221670817919602316555661467531821894348413295098743123298498590415117799804042548809229895529506118927077680223 : Int) * (((35 * 2 ^ 429 : Nat) : Int) : Int) = (2431339458667487837285282834150228607691825075463396428603804041078424956252891292357371676317048715279932443560996333001445632139 : Int) * 549755813888 * ((35 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) = N3.frac (2431339458667487837285282834150228607691825075463396428603804041078424956252891292357371676317048715279932443560996333001445632139) (((35 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (27570391893 : Int) * (192892468956948202444612319508573286944804199352555994312544025190697746901043689502463791581477295863988194968630711569046801 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) = N3.frac (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat)) = N3.frac (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((2431339458667487837285282834150228607691825075463396428603804041078424956252891292357371676317048715279932443560996333001445632139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) - ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat))) = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((2431339458667487837285282834150228607691825075463396428603804041078424956252891292357371676317048715279932443560996333001445632139 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5318120962351398886699862275307094694379392436302065634423117900323200940173900810297536922944003286852062561210839559554069232027984293 : Int) * ((35 * 2 ^ 429 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9552754405450690214774759846655939437918099103039537204523500113492764772603086834122841117274047470574417793105909849794399852796600051584346576178469263 : Int) * ((35 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) + ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat))) = N3.frac (9552754405450690214774759846655939437918099103039537204523500113492764772603086834122841117274047470574417793105909849794399852796600051584346576178469263) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((55140783787 : Int) * 549755813888 - (27570391893 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G021082P00AtanUp - q11EdgeS001G021082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((9552754405450690214774759846655939437918099103039537204523500113492764772603086834122841117274047470574417793105909849794399852796600051584346576178469263 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 507 : Nat) : Int)) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * ((455 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) + ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P00AtanUp - q11EdgeS001G021082P00AtanDown)) = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G021082P00AtanSeries.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dab489ebeb3f83bd
  have hBridge52 : q11EdgeS001G021082P00AtanSeries.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fefdbb504068ff0b
  have hInt53 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) - ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat))) = q11EdgeS001G021082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanH0) + ((q11EdgeS001G021082P00AtanDown * q11EdgeS001G021082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G021082P00AtanUp - q11EdgeS001G021082P00AtanDown)) = q11EdgeS001G021082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4d8ddb9f115b9966 : q11EdgeS001G021082P00AtanShifted.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e19744abfa696dc : q11EdgeS001G021082P00AtanShifted.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanShifted_exact : atanS q11EdgeS001G021082P00AtanReduced = q11EdgeS001G021082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G021082P00AtanReduced q11EdgeS001G021082P00AtanRatio q11EdgeS001G021082P00AtanIndex q11EdgeS001G021082P00AtanSeries q11EdgeS001G021082P00AtanShifted
    q11EdgeS001G021082P00AtanIndex_exact q11EdgeS001G021082P00AtanRatio_exact q11EdgeS001G021082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00AtanSeries.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dab489ebeb3f83bd
  have hBridge5 : q11EdgeS001G021082P00AtanSeries.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fefdbb504068ff0b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G021082P00AtanSeries.lo) = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 507 : Nat) : Int) + (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * 1) * (((455 * 2 ^ 507 : Nat) : Int) : Int) = (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * 1 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G021082P00AtanSeries.hi) = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G021082P00AtanShifted.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8ddb9f115b9966
  have hBridge17 : q11EdgeS001G021082P00AtanShifted.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e19744abfa696dc
  have hInt18 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G021082P00AtanSeries.lo) = q11EdgeS001G021082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * ((455 * 2 ^ 507 : Nat) : Int) = (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G021082P00AtanSeries.hi) = q11EdgeS001G021082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G021082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e5035ca6dde96bad : q11EdgeS001G021082P00AtanPositive.lo = N3.frac (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81bf491d4dc50a42 : q11EdgeS001G021082P00AtanPositive.hi = N3.frac (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G021082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G021082P00AtanPositive_exact : atanP q11EdgeS001G021082P00AtanMagnitude = q11EdgeS001G021082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G021082P00AtanMagnitude q11EdgeS001G021082P00AtanReduced q11EdgeS001G021082P00AtanShifted q11EdgeS001G021082P00AtanPositive
    q11EdgeS001G021082P00AtanReduced_exact q11EdgeS001G021082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00AtanMagnitude = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (1 : Int) * 288264742000000000 < (5748021952963490397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5459757210963490396 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G021082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G021082P00AtanShifted.lo = N3.frac (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4d8ddb9f115b9966
  have hBridge24 : q11EdgeS001G021082P00AtanShifted.hi = N3.frac (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503) (((455 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3e19744abfa696dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (9552754405624078348367750137827646803586542788234314078902474951583696952367435484167151829817350604960878833984537932516597120059469781678838296126511503 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Int) * 100000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P00AtanShifted.hi) = N3.frac (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 507 : Nat) : Int) - (9552754405450689842506292482058017368927739831542908597966029572348170362984833811498775305100990749746833187025679770150020568037830882799500334219568753 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) = (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Int) * 200000000000000000000 * ((455 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P00AtanShifted.lo) = N3.frac (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G021082P00AtanPositive.lo = N3.frac (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5035ca6dde96bad
  have hBridge46 : q11EdgeS001G021082P00AtanPositive.hi = N3.frac (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81bf491d4dc50a42
  have hInt47 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G021082P00AtanShifted.hi) = q11EdgeS001G021082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) = (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G021082P00AtanShifted.lo) = q11EdgeS001G021082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G021082P00AtanValue_exact : atanI q11EdgeS001G021082P00AtanArgument = q11EdgeS001G021082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G021082P00AtanArgument q11EdgeS001G021082P00AtanMagnitude q11EdgeS001G021082P00AtanPositive q11EdgeS001G021082P00AtanValue
    q11EdgeS001G021082P00AtanMagnitude_exact q11EdgeS001G021082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00AtanArgument = N3.frac (5748021952963490397) (288264742000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (288264742000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 288264741999999999 rfl
  have hInt7 : (0 : Int) * 288264742000000000 ≤ (5748021952963490397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5748021952963490397 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G021082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G021082P00AtanPositive.lo = N3.frac (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e5035ca6dde96bad
  have hBridge10 : q11EdgeS001G021082P00AtanPositive.hi = N3.frac (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203) (((8678436279296875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_81bf491d4dc50a42
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1672014199991 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) ≤ (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1787705166241937000258570894787532532689355291057638696263040474595052717739658447252509377755657302382184838693162301059963430922857536077102557821270159012133972475904 rfl
  have hInt13 : (5529545239973097582321358224121782127787774262437467652192745085038881390325380961563894017904250424319916413569745671730031924951451152018323154028709968356250165160429 : Int) * 1099511627776 < ((1672014199991 : Int)+1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1848507545166130750854713558475547580246611825518519700257705551976580283637604547063623171092698145624781570677052133288654371148377458647664239183529840987866027524095 rfl
  have hBridge14 : (rdn q11EdgeS001G021082P00AtanPositive.lo) = N3.frac (1672014199991) 1099511627776 := root129_rdn_cert (1672014199991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1672014199993 : Int)-1) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) < (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1787712993267836492571521013087526928991349094738358893305030379949115939909008858609986283506658094092007222650742217736178488081735425298198648078685729395861018902527 rfl
  have hInt17 : (5529545239976404705635541821701528106089902935922414901682756901884646829474858655485135219042353930133439780456726900614326716257748156556996975039549517925516088989203 : Int) * 1099511627776 ≤ (1672014199993 : Int) * ((8678436279296875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1848499718140231258541763440175553183944618021837799503215715646622517061468254135706146265341697353914959186719472216612439313989499569426568148926114270604138981097472 rfl
  have hBridge18 : (rup q11EdgeS001G021082P00AtanPositive.hi) = N3.frac (1672014199993) 1099511627776 := root129_rup_cert (1672014199993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G021082P00AtanValue.lo = N3.frac (1672014199991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G021082P00AtanValue.hi = N3.frac (1672014199993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672014199991 : Int) * 1099511627776 = (1672014199991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G021082P00AtanPositive.lo) = q11EdgeS001G021082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672014199993 : Int) * 1099511627776 = (1672014199993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G021082P00AtanPositive.hi) = q11EdgeS001G021082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G021082P00 : EV := ⟨⟨((-185254040263 : Rat) / 549755813888), ((-185254040261 : Rat) / 549755813888)⟩, ⟨((843387709775 : Rat) / 1099511627776), ((52711731861 : Rat) / 68719476736)⟩, ⟨((1672014199991 : Rat) / 1099511627776), ((1672014199993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G021082P00AtU_exact : edge q11EdgeS001G021082P00U q11EdgeS001G021082Y = q11EdgeS001G021082P00 := by
  refine q11Edge082_exact q11EdgeS001G021082P00U q11EdgeS001G021082Y q11EdgeS001G021082P00LogArgument q11EdgeS001G021082P00AtanArgument q11EdgeS001G021082P00LogValue q11EdgeS001G021082P00AtanValue q11EdgeS001G021082P00
    q11EdgeS001G021082P00LogArgument_exact q11EdgeS001G021082P00AtanArgument_exact q11EdgeS001G021082P00LogValue_exact q11EdgeS001G021082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G021082P00U = N3.frac (17244065858890471191) (8017826439554045000) := rfl
  have hBridge5 : q11EdgeS001G021082Y = N3.frac (172958845200000) (1603565287910809) := rfl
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
  have hInt17 : 0 < (8017826439554045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8017826439554044999 rfl
  have hInt18 : (0 : Int) * 8017826439554045000 ≤ (17244065858890471191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17244065858890471191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G021082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1603565287910809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603565287910808 rfl
  have hInt22 : (0 : Int) * 1603565287910809 ≤ (172958845200000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 172958845200000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G021082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G021082P00LogValue.lo = N3.frac (843387709775) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G021082P00LogValue.hi = N3.frac (52711731861) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (843387709775 : Int) * (1099511627776 : Int) = (843387709775 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) = N3.frac (843387709775) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (52711731861 : Int) * (68719476736 : Int) = (52711731861 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) = N3.frac (52711731861) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G021082P00AtanValue.lo = N3.frac (1672014199991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G021082P00AtanValue.hi = N3.frac (1672014199993) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((843387709775 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256123918001 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256123918001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17244065858890471191 : Int) * (-256123918001 : Int) * (8815693399779518489475153920000 : Int) = (-4416617710046306680163936809191 : Int) * 8017826439554045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) - (1 : Rat))) = N3.frac (-4416617710046306680163936809191) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (172958845200000 : Int) * (1672014199991 : Int) * (13774520937155497639804928 : Int) = (2259294103034728206196875 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.lo) = N3.frac (2259294103034728206196875) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (8815693399779518489475153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4416617710046306680163936809191 : Int) * 13774520937155497639804928 + (2259294103034728206196875 : Int) * 8815693399779518489475153920000) * (8815693399779518489475153920000 : Int) = (-2970669484104080628197936809191 : Int) * 8815693399779518489475153920000 * 13774520937155497639804928 := rfl
  have hBridge57 : ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.lo)) = N3.frac (-2970669484104080628197936809191) (8815693399779518489475153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((52711731861 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16007744875 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) - (1 : Rat)) = N3.frac (-16007744875) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8017826439554045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (4407846699889759244737576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17244065858890471191 : Int) * (-16007744875 : Int) * (4407846699889759244737576960 : Int) = (-2208308855014531307152523169 : Int) * 8017826439554045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) - (1 : Rat))) = N3.frac (-2208308855014531307152523169) (4407846699889759244737576960) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1603565287910809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (172958845200000 : Int) * (1672014199993 : Int) * (13774520937155497639804928 : Int) = (2259294103037430688153125 : Int) * 1603565287910809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.hi) = N3.frac (2259294103037430688153125) (13774520937155497639804928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (4407846699889759244737576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13774520937155497639804928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (4407846699889759244737576960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2208308855014531307152523169 : Int) * 13774520937155497639804928 + (2259294103037430688153125 : Int) * 4407846699889759244737576960) * (4407846699889759244737576960 : Int) = (-1485334742042553486943523169 : Int) * 4407846699889759244737576960 * 13774520937155497639804928 := rfl
  have hBridge77 : ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.hi)) = N3.frac (-1485334742042553486943523169) (4407846699889759244737576960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (8815693399779518489475153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-370508080526 : Int) * 8815693399779518489475153920000 ≤ (-2970669484104080628197936809191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6268698630104065469220634230784 rfl
  have hInt80 : (-2970669484104080628197936809191 : Int) * 1099511627776 < ((-370508080526 : Int)+1) * 8815693399779518489475153920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2546994769675453020254519689215 rfl
  have hBridge81 : (rdn ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.lo))) = N3.frac (-370508080526) 1099511627776 := root129_rdn_cert (-370508080526 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4407846699889759244737576960 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-370508080522 : Int)-1) * 4407846699889759244737576960 < (-1485334742042553486943523169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341685983495905772029607935 rfl
  have hInt84 : (-1485334742042553486943523169 : Int) * 1099511627776 ≤ (-370508080522 : Int) * 4407846699889759244737576960 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4066160716393853472707969024 rfl
  have hBridge85 : (rup ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.hi))) = N3.frac (-370508080522) 1099511627776 := root129_rup_cert (-370508080522 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G021082P00.g.lo = N3.frac (-185254040263) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-370508080526 : Int) * 549755813888 = (-185254040263 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.lo))) = q11EdgeS001G021082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G021082P00.g.hi = N3.frac (-185254040261) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-370508080522 : Int) * 549755813888 = (-185254040261 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G021082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G021082Y * q11EdgeS001G021082P00AtanValue.hi))) = q11EdgeS001G021082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G021082P00.l.lo = N3.frac (843387709775) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (843387709775 : Int) * 1099511627776 = (843387709775 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.lo) = q11EdgeS001G021082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G021082P00.l.hi = N3.frac (52711731861) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (52711731861 : Int) * 68719476736 = (52711731861 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G021082P00LogValue.hi) = q11EdgeS001G021082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G021082P00.a.lo = N3.frac (1672014199991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672014199991 : Int) * 1099511627776 = (1672014199991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G021082P00AtanValue.lo = q11EdgeS001G021082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G021082P00.a.hi = N3.frac (1672014199993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672014199993 : Int) * 1099511627776 = (1672014199993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G021082P00AtanValue.hi = q11EdgeS001G021082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G021082P00_exact : edge (q11EdgeS001G021082X - pinnedEdge 0) q11EdgeS001G021082Y = q11EdgeS001G021082P00 := by
  rw [q11EdgeS001G021082P00U_exact]
  exact q11EdgeS001G021082P00AtU_exact

end Li2Lean.P0.Q11Data
end
