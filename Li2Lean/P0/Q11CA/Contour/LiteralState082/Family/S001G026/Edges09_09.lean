/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082F00U : Rat := ((14536557919165389900981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082F00LogArgument : Rat := ((211653171138611090638505816656424504984762361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082F00AtanArgument : Rat := ((4845519306388463300327 : Rat) / 194837539550000000000)
theorem q11EdgeS001G026082F00U_exact : q11EdgeS001G026082X + frequencyEdge 0 = q11EdgeS001G026082F00U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 2 + (1 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (14536557919165389900981 : Int) * 5013030071942223845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G026082X + frequencyEdge 0) = N3.frac (14536557919165389900981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082F00U = N3.frac (14536557919165389900981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14536557919165389900981 : Int) * 5013030071942223845000 = (14536557919165389900981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X + frequencyEdge 0) = q11EdgeS001G026082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082F00LogArgument_exact : q11EdgeS001G026082F00U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082F00LogArgument := by
  have hBridge1 : q11EdgeS001G026082F00U = N3.frac (14536557919165389900981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14536557919165389900981 : Int) * (14536557919165389900981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (211311516137250010310683316656424504984762361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082F00U * q11EdgeS001G026082F00U) = N3.frac (211311516137250010310683316656424504984762361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00U ^ 2) = (q11EdgeS001G026082F00U * q11EdgeS001G026082F00U) := pow_two q11EdgeS001G026082F00U
  have hBridge8 : (q11EdgeS001G026082F00U ^ 2) = N3.frac (211311516137250010310683316656424504984762361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211311516137250010310683316656424504984762361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082F00U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082F00LogArgument = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 = (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082F00U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082F00AtanArgument_exact : q11EdgeS001G026082F00U / q11EdgeS001G026082Y = q11EdgeS001G026082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G026082F00U = N3.frac (14536557919165389900981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14536557919165389900981 : Int) * 1002606014388444769 * (194837539550000000000 : Int) = (4845519306388463300327 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082F00U / q11EdgeS001G026082Y) = N3.frac (4845519306388463300327) (194837539550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082F00AtanArgument = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hInt10 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4845519306388463300327 : Int) * 194837539550000000000 = (4845519306388463300327 : Int) * 194837539550000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082F00U / q11EdgeS001G026082Y) = q11EdgeS001G026082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082F00LogK : Int := 3
def q11EdgeS001G026082F00LogDown : Rat := ((144691831067 : Rat) / 137438953472)
def q11EdgeS001G026082F00LogUp : Rat := ((1157534648537 : Rat) / 1099511627776)
def q11EdgeS001G026082F00LogY : Rat := ((7252877595 : Rat) / 282130784539)
theorem q11EdgeS001G026082F00LogK_exact : logRed q11EdgeS001G026082F00LogArgument = q11EdgeS001G026082F00LogK := by
  have hBridge1 : q11EdgeS001G026082F00LogArgument = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5018078389340795939656975798605880626688759 : Int) * 211653171138611090638505816656424504984762361 + (42263124521813423421447107295661649461010797 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082F00LogArgument.num = (211653171138611090638505816656424504984762361 : Int) ∧ q11EdgeS001G026082F00LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-5018078389340795939656975798605880626688759) (42263124521813423421447107295661649461010797) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211653171138611090638505816656424504984762361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211653171138611090638505816656424504984762361 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211653171138611090638505816656424504984762361 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (201043764017576463832674174112692672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211653171138611090638505816656424504984762361 : Int) * 1 * (201043764017576463832674174112692672200000000 : Int) = (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082F00LogArgument / pow2z (3 : Int)) = N3.frac (211653171138611090638505816656424504984762361) (201043764017576463832674174112692672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (201043764017576463832674174112692672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201043764017576463832674174112692672199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211653171138611090638505816656424504984762361 : Int) * 3 ≤ (4 : Int) * 201043764017576463832674174112692672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 169215542654472583415179246481497173845712917 rfl
  have hBridge42 : (q11EdgeS001G026082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (201043764017576463832674174112692672200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201043764017576463832674174112692672199999999 rfl
  have hInt45 : (2 : Int) * 201043764017576463832674174112692672200000000 ≤ (211653171138611090638505816656424504984762361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 232871985380680344250169101743888170554287083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G026082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211653171138611090638505816656424504984762361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G026082F00LogDown_exact : rdn (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK) = q11EdgeS001G026082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogArgument = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201043764017576463832674174112692672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211653171138611090638505816656424504984762361 : Int) * 1 * (201043764017576463832674174112692672200000000 : Int) = (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK) = N3.frac (211653171138611090638505816656424504984762361) (201043764017576463832674174112692672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201043764017576463832674174112692672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157534648536 : Int) * 201043764017576463832674174112692672200000000 ≤ (211653171138611090638505816656424504984762361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126688202689990011809739232241431720446939136 rfl
  have hInt18 : (211653171138611090638505816656424504984762361 : Int) * 1099511627776 < ((1157534648536 : Int)+1) * 201043764017576463832674174112692672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74355561327586452022934941871260951753060863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK)) = N3.frac (1157534648536) 1099511627776 := root129_rdn_cert (1157534648536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F00LogDown = N3.frac (144691831067) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157534648536 : Int) * 137438953472 = (144691831067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK)) = q11EdgeS001G026082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F00LogUp_exact : rup (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK) = q11EdgeS001G026082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G026082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogArgument = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201043764017576463832674174112692672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211653171138611090638505816656424504984762361 : Int) * 1 * (201043764017576463832674174112692672200000000 : Int) = (211653171138611090638505816656424504984762361 : Int) * 25130470502197057979084271764086584025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK) = N3.frac (211653171138611090638505816656424504984762361) (201043764017576463832674174112692672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201043764017576463832674174112692672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157534648537 : Int)-1) * 201043764017576463832674174112692672200000000 < (211653171138611090638505816656424504984762361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126688202689990011809739232241431720446939135 rfl
  have hInt18 : (211653171138611090638505816656424504984762361 : Int) * 1099511627776 ≤ (1157534648537 : Int) * 201043764017576463832674174112692672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74355561327586452022934941871260951753060864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK)) = N3.frac (1157534648537) 1099511627776 := root129_rup_cert (1157534648537 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F00LogUp = N3.frac (1157534648537) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157534648537 : Int) * 1099511627776 = (1157534648537 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082F00LogArgument / pow2z q11EdgeS001G026082F00LogK)) = q11EdgeS001G026082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F00LogY_exact : logCoordinate q11EdgeS001G026082F00LogDown = q11EdgeS001G026082F00LogY := by
  have hBridge1 : q11EdgeS001G026082F00LogDown = N3.frac (144691831067) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((144691831067 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (7252877595 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082F00LogDown - (1 : Rat)) = N3.frac (7252877595) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((144691831067 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (282130784539 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082F00LogDown + (1 : Rat)) = N3.frac (282130784539) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7252877595 : Int) * 137438953472 * (282130784539 : Int) = (7252877595 : Int) * 137438953472 * (282130784539 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082F00LogDown - (1 : Rat)) / (q11EdgeS001G026082F00LogDown + (1 : Rat))) = N3.frac (7252877595) (282130784539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082F00LogDown = ((q11EdgeS001G026082F00LogDown - (1 : Rat)) / (q11EdgeS001G026082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082F00LogDown = N3.frac (7252877595) (282130784539) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt23 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7252877595 : Int) * 282130784539 = (7252877595 : Int) * 282130784539 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082F00LogDown = q11EdgeS001G026082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082F00LogH0 : Rat := ((246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252 : Rat) / 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277)
def q11EdgeS001G026082F00LogH1 : Rat := ((3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917 : Rat) / 9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111)
def q11EdgeS001G026082F00LogH2 : Rat := ((38850682436003699013729791231448206183671561465779476006742713228869472 : Rat) / 194161710225348243992359570024165463988420753715091630079513498166902985)
def q11EdgeS001G026082F00LogH3 : Rat := ((69729714685824330882515894480641980944084036551 : Rat) / 487857101639387010556059092995785797390506328957)
def q11EdgeS001G026082F00LogH4 : Rat := ((876049013531180532723956 : Rat) / 7880180178874572502809579)
def q11EdgeS001G026082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F00LogP1 : Rat := ((52604233408052984025 : Rat) / 79597779584591641442521)
def q11EdgeS001G026082F00LogP2 : Rat := ((2767205372448917662499993421706905200625 : Rat) / 6335806514797233903325442766179036329746835441)
def q11EdgeS001G026082F00LogP3 : Rat := ((145566717300321054953757390518587456152962121687822545015625 : Rat) / 504316130455449984395739142919910296073820139519718519687048047186761)
def q11EdgeS001G026082F00LogP4 : Rat := ((7657425573310153118712856560728476961354556800590611018166085138920671500390625 : Rat) / 40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481)
def q11EdgeS001G026082F00LogP5 : Rat := ((402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625 : Rat) / 3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601)
def q11EdgeS001G026082F00LogP6 : Rat := ((21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625 : Rat) / 254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121)
theorem q11EdgeS001G026082F00LogH6_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 6 0 = q11EdgeS001G026082F00LogH6 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082F00LogH5_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 5 1 = q11EdgeS001G026082F00LogH5 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79597779584591641442521 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH6)) = q11EdgeS001G026082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 5 0 q11EdgeS001G026082F00LogH6 q11EdgeS001G026082F00LogH5 q11EdgeS001G026082F00LogH6_exact hBridge32
theorem q11EdgeS001G026082F00LogH4_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 4 2 = q11EdgeS001G026082F00LogH4 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH4 = N3.frac (876049013531180532723956) (7880180178874572502809579) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875575575430508055867731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (1 : Int) * (875575575430508055867731 : Int) = (52604233408052984025 : Int) * 79597779584591641442521 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH5) = N3.frac (52604233408052984025) (875575575430508055867731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875575575430508055867731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7880180178874572502809579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 875575575430508055867731 + (52604233408052984025 : Int) * 9) * (7880180178874572502809579 : Int) = (876049013531180532723956 : Int) * 9 * 875575575430508055867731 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH5)) = N3.frac (876049013531180532723956) (7880180178874572502809579) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7880180178874572502809579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7880180178874572502809579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (876049013531180532723956 : Int) * 7880180178874572502809579 = (876049013531180532723956 : Int) * 7880180178874572502809579 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH5)) = q11EdgeS001G026082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 4 1 q11EdgeS001G026082F00LogH5 q11EdgeS001G026082F00LogH4 q11EdgeS001G026082F00LogH5_exact hBridge32
theorem q11EdgeS001G026082F00LogH3_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 3 3 = q11EdgeS001G026082F00LogH3 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH3 = N3.frac (69729714685824330882515894480641980944084036551) (487857101639387010556059092995785797390506328957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH4 = N3.frac (876049013531180532723956) (7880180178874572502809579) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7880180178874572502809579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69693871662769572936579870427969399627215189851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (876049013531180532723956 : Int) * (69693871662769572936579870427969399627215189851 : Int) = (5120431864965420848003436096083045266978100 : Int) * 79597779584591641442521 * 7880180178874572502809579 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH4) = N3.frac (5120431864965420848003436096083045266978100) (69693871662769572936579870427969399627215189851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69693871662769572936579870427969399627215189851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (487857101639387010556059092995785797390506328957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69693871662769572936579870427969399627215189851 + (5120431864965420848003436096083045266978100 : Int) * 7) * (487857101639387010556059092995785797390506328957 : Int) = (69729714685824330882515894480641980944084036551 : Int) * 7 * 69693871662769572936579870427969399627215189851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH4)) = N3.frac (69729714685824330882515894480641980944084036551) (487857101639387010556059092995785797390506328957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (487857101639387010556059092995785797390506328957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (487857101639387010556059092995785797390506328957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69729714685824330882515894480641980944084036551 : Int) * 487857101639387010556059092995785797390506328957 = (69729714685824330882515894480641980944084036551 : Int) * 487857101639387010556059092995785797390506328957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH4)) = q11EdgeS001G026082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 3 2 q11EdgeS001G026082F00LogH4 q11EdgeS001G026082F00LogH3 q11EdgeS001G026082F00LogH4_exact hBridge32
theorem q11EdgeS001G026082F00LogH2_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 2 4 = q11EdgeS001G026082F00LogH2 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH2 = N3.frac (38850682436003699013729791231448206183671561465779476006742713228869472) (194161710225348243992359570024165463988420753715091630079513498166902985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH3 = N3.frac (69729714685824330882515894480641980944084036551) (487857101639387010556059092995785797390506328957) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (487857101639387010556059092995785797390506328957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38832342045069648798471914004833092797684150743018326015902699633380597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (69729714685824330882515894480641980944084036551 : Int) * (38832342045069648798471914004833092797684150743018326015902699633380597 : Int) = (3668078186810043051575445323022677197482144552229998168002719097775 : Int) * 79597779584591641442521 * 487857101639387010556059092995785797390506328957 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH3) = N3.frac (3668078186810043051575445323022677197482144552229998168002719097775) (38832342045069648798471914004833092797684150743018326015902699633380597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38832342045069648798471914004833092797684150743018326015902699633380597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (194161710225348243992359570024165463988420753715091630079513498166902985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38832342045069648798471914004833092797684150743018326015902699633380597 + (3668078186810043051575445323022677197482144552229998168002719097775 : Int) * 5) * (194161710225348243992359570024165463988420753715091630079513498166902985 : Int) = (38850682436003699013729791231448206183671561465779476006742713228869472 : Int) * 5 * 38832342045069648798471914004833092797684150743018326015902699633380597 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH3)) = N3.frac (38850682436003699013729791231448206183671561465779476006742713228869472) (194161710225348243992359570024165463988420753715091630079513498166902985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (194161710225348243992359570024165463988420753715091630079513498166902985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (194161710225348243992359570024165463988420753715091630079513498166902985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38850682436003699013729791231448206183671561465779476006742713228869472 : Int) * 194161710225348243992359570024165463988420753715091630079513498166902985 = (38850682436003699013729791231448206183671561465779476006742713228869472 : Int) * 194161710225348243992359570024165463988420753715091630079513498166902985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH3)) = q11EdgeS001G026082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 2 3 q11EdgeS001G026082F00LogH3 q11EdgeS001G026082F00LogH2 q11EdgeS001G026082F00LogH3_exact hBridge32
theorem q11EdgeS001G026082F00LogH1_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 1 5 = q11EdgeS001G026082F00LogH1 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH1 = N3.frac (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917) (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH2 = N3.frac (38850682436003699013729791231448206183671561465779476006742713228869472) (194161710225348243992359570024165463988420753715091630079513498166902985) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (194161710225348243992359570024165463988420753715091630079513498166902985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (38850682436003699013729791231448206183671561465779476006742713228869472 : Int) * (3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037 : Int) = (408742073385136614239815523094169824510123914060064593823824272979177437028001365365236960 : Int) * 79597779584591641442521 * 194161710225348243992359570024165463988420753715091630079513498166902985 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH2) = N3.frac (408742073385136614239815523094169824510123914060064593823824272979177437028001365365236960) (3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037 + (408742073385136614239815523094169824510123914060064593823824272979177437028001365365236960 : Int) * 3) * (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 : Int) = (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917 : Int) * 3 * 3090968202856924521853071733182350008841404249681662247640214140581973704785403122252892165037 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH2)) = N3.frac (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917) (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917 : Int) * 9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 = (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917 : Int) * 9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH2)) = q11EdgeS001G026082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 1 4 q11EdgeS001G026082F00LogH2 q11EdgeS001G026082F00LogH1 q11EdgeS001G026082F00LogH2_exact hBridge32
theorem q11EdgeS001G026082F00LogH0_exact : hsum (q11EdgeS001G026082F00LogY ^ 2) 0 6 = q11EdgeS001G026082F00LogH0 := by
  have hBridge1 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt2 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge6 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge8 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F00LogH0 = N3.frac (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252) (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F00LogH1 = N3.frac (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917) (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111) := rfl
  have hInt19 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52604233408052984025 : Int) * (3092194429077079931695791179751632518314934621423842441421685613400911237096487126348987875917 : Int) * (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) = (54220839163417283885644392400303509518248131889593712179539267921216511674065403742446148763538220989159427741975 : Int) * 79597779584591641442521 * 9272904608570773565559215199547050026524212749044986742920642421745921114356209366758676495111 := rfl
  have hBridge23 : ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH1) = N3.frac (54220839163417283885644392400303509518248131889593712179539267921216511674065403742446148763538220989159427741975) (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 + (54220839163417283885644392400303509518248131889593712179539267921216511674065403742446148763538220989159427741975 : Int) * 1) * (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) = (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252 : Int) * 1 * 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH1)) = N3.frac (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252) (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252 : Int) * 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 = (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252 : Int) * 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F00LogY ^ 2) * q11EdgeS001G026082F00LogH1)) = q11EdgeS001G026082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 0 5 q11EdgeS001G026082F00LogH1 q11EdgeS001G026082F00LogH0 q11EdgeS001G026082F00LogH1_exact hBridge32
theorem q11EdgeS001G026082F00LogP0_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F00LogP0 := by
  have hBridge1 : q11EdgeS001G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082F00LogP1_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F00LogP1 := by
  have hBridge1 : q11EdgeS001G026082F00LogP1 = N3.frac (52604233408052984025) (79597779584591641442521) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52604233408052984025 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 1 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP0 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52604233408052984025 : Int) * 79597779584591641442521 = (52604233408052984025 : Int) * 79597779584591641442521 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP0 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 0 q11EdgeS001G026082F00LogP0 q11EdgeS001G026082F00LogP1 q11EdgeS001G026082F00LogP0_exact hBridge19
theorem q11EdgeS001G026082F00LogP2_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F00LogP2 := by
  have hBridge1 : q11EdgeS001G026082F00LogP2 = N3.frac (2767205372448917662499993421706905200625) (6335806514797233903325442766179036329746835441) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP1 = N3.frac (52604233408052984025) (79597779584591641442521) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6335806514797233903325442766179036329746835441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52604233408052984025 : Int) * (52604233408052984025 : Int) * (6335806514797233903325442766179036329746835441 : Int) = (2767205372448917662499993421706905200625 : Int) * 79597779584591641442521 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP1 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (2767205372448917662499993421706905200625) (6335806514797233903325442766179036329746835441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6335806514797233903325442766179036329746835441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6335806514797233903325442766179036329746835441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2767205372448917662499993421706905200625 : Int) * 6335806514797233903325442766179036329746835441 = (2767205372448917662499993421706905200625 : Int) * 6335806514797233903325442766179036329746835441 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP1 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 1 q11EdgeS001G026082F00LogP1 q11EdgeS001G026082F00LogP2 q11EdgeS001G026082F00LogP1_exact hBridge19
theorem q11EdgeS001G026082F00LogP3_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F00LogP3 := by
  have hBridge1 : q11EdgeS001G026082F00LogP3 = N3.frac (145566717300321054953757390518587456152962121687822545015625) (504316130455449984395739142919910296073820139519718519687048047186761) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP2 = N3.frac (2767205372448917662499993421706905200625) (6335806514797233903325442766179036329746835441) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (6335806514797233903325442766179036329746835441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504316130455449984395739142919910296073820139519718519687048047186761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2767205372448917662499993421706905200625 : Int) * (52604233408052984025 : Int) * (504316130455449984395739142919910296073820139519718519687048047186761 : Int) = (145566717300321054953757390518587456152962121687822545015625 : Int) * 6335806514797233903325442766179036329746835441 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP2 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (145566717300321054953757390518587456152962121687822545015625) (504316130455449984395739142919910296073820139519718519687048047186761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504316130455449984395739142919910296073820139519718519687048047186761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504316130455449984395739142919910296073820139519718519687048047186761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145566717300321054953757390518587456152962121687822545015625 : Int) * 504316130455449984395739142919910296073820139519718519687048047186761 = (145566717300321054953757390518587456152962121687822545015625 : Int) * 504316130455449984395739142919910296073820139519718519687048047186761 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP2 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 2 q11EdgeS001G026082F00LogP2 q11EdgeS001G026082F00LogP3 q11EdgeS001G026082F00LogP2_exact hBridge19
theorem q11EdgeS001G026082F00LogP4_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F00LogP4 := by
  have hBridge1 : q11EdgeS001G026082F00LogP4 = N3.frac (7657425573310153118712856560728476961354556800590611018166085138920671500390625) (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP3 = N3.frac (145566717300321054953757390518587456152962121687822545015625) (504316130455449984395739142919910296073820139519718519687048047186761) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (504316130455449984395739142919910296073820139519718519687048047186761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145566717300321054953757390518587456152962121687822545015625 : Int) * (52604233408052984025 : Int) * (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 : Int) = (7657425573310153118712856560728476961354556800590611018166085138920671500390625 : Int) * 504316130455449984395739142919910296073820139519718519687048047186761 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP3 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (7657425573310153118712856560728476961354556800590611018166085138920671500390625) (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7657425573310153118712856560728476961354556800590611018166085138920671500390625 : Int) * 40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 = (7657425573310153118712856560728476961354556800590611018166085138920671500390625 : Int) * 40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP3 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 3 q11EdgeS001G026082F00LogP3 q11EdgeS001G026082F00LogP4 q11EdgeS001G026082F00LogP3_exact hBridge19
theorem q11EdgeS001G026082F00LogP5_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F00LogP5 := by
  have hBridge1 : q11EdgeS001G026082F00LogP5 = N3.frac (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625) (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP4 = N3.frac (7657425573310153118712856560728476961354556800590611018166085138920671500390625) (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7657425573310153118712856560728476961354556800590611018166085138920671500390625 : Int) * (52604233408052984025 : Int) * (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 : Int) = (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625 : Int) * 40142444192947071712377554976394155958979275969891717501820962864700957205005235353933664481 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP4 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625) (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625 : Int) * 3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 = (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625 : Int) * 3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP4 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 4 q11EdgeS001G026082F00LogP4 q11EdgeS001G026082F00LogP5 q11EdgeS001G026082F00LogP4_exact hBridge19
theorem q11EdgeS001G026082F00LogP6_exact : (q11EdgeS001G026082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F00LogP6 := by
  have hBridge1 : q11EdgeS001G026082F00LogP6 = N3.frac (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625) (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121) := rfl
  have hBridge2 : q11EdgeS001G026082F00LogP5 = N3.frac (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625) (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601) := rfl
  have hBridge3 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hInt4 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge8 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge10 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge9.trans hBridge8
  have hInt11 : (3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (402813002163201231061002143536580638547280753424194548124331683706334896111794702006793484384765625 : Int) * (52604233408052984025 : Int) * (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 : Int) = (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625 : Int) * 3195249424856971715128704010761978239365369374809993496994711007842063582591372272140514838482206177149282460796601 * 79597779584591641442521 := rfl
  have hBridge15 : (q11EdgeS001G026082F00LogP5 * (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625) (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625 : Int) * 254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 = (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625 : Int) * 254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 := rfl
  have hBridge19 : (q11EdgeS001G026082F00LogP5 * (q11EdgeS001G026082F00LogY ^ 2)) = q11EdgeS001G026082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00LogY ^ 2) 5 q11EdgeS001G026082F00LogP5 q11EdgeS001G026082F00LogP6 q11EdgeS001G026082F00LogP5_exact hBridge19
def q11EdgeS001G026082F00LogPositive : QI := ⟨((2342914006565 : Rat) / 1099511627776), ((2342914006567 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F00LogPositive_exact : logPos q11EdgeS001G026082F00LogArgument q11EdgeS001G026082F00LogK = q11EdgeS001G026082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082F00LogArgument q11EdgeS001G026082F00LogK q11EdgeS001G026082F00LogDown q11EdgeS001G026082F00LogUp q11EdgeS001G026082F00LogY q11EdgeS001G026082F00LogH0 q11EdgeS001G026082F00LogP6 q11EdgeS001G026082F00LogPositive
    q11EdgeS001G026082F00LogDown_exact q11EdgeS001G026082F00LogUp_exact q11EdgeS001G026082F00LogY_exact q11EdgeS001G026082F00LogH0_exact q11EdgeS001G026082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00LogDown = N3.frac (144691831067) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G026082F00LogUp = N3.frac (1157534648537) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082F00LogY = N3.frac (7252877595) (282130784539) := rfl
  have hBridge7 : q11EdgeS001G026082F00LogH0 = N3.frac (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252) (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277) := rfl
  have hBridge8 : q11EdgeS001G026082F00LogP6 = N3.frac (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625) (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (144691831067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144691831066 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (282130784539 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282130784538 rfl
  have hInt15 : (0 : Int) * 282130784539 ≤ (7252877595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7252877595 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G026082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7252877595 : Int) * (246088426553150239348795853221072627940651689992259092980772286871760112371209730358562088711893413861483908909080252 : Int) * (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) = (1784849235336146447641768834056026245058523632043741698915265085249101557231829376363606289634894151424019076379689051787753940 : Int) * 282130784539 * 246034205713986822064910208828672324431133441860369499268592747603838895859535664954819642563129875640494749481338277 := rfl
  have hBridge21 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0) = N3.frac (1784849235336146447641768834056026245058523632043741698915265085249101557231829376363606289634894151424019076379689051787753940) (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1784849235336146447641768834056026245058523632043741698915265085249101557231829376363606289634894151424019076379689051787753940 : Int) * (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) = (3569698470672292895283537668112052490117047264087483397830530170498203114463658752727212579269788302848038152759378103575507880 : Int) * 1 * 69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) = N3.frac (3569698470672292895283537668112052490117047264087483397830530170498203114463658752727212579269788302848038152759378103575507880) (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (71755665215656199115317396506712573840287260837519786979743246473610475285020142162392214602664177881248850946510473869965750729817307661102857598219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7252877595 : Int) * (21189669185591589121382836353093173410453034573799730331054878853240354696318068706937130187515809713021479531494140625 : Int) * (71755665215656199115317396506712573840287260837519786979743246473610475285020142162392214602664177881248850946510473869965750729817307661102857598219 : Int) = (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 282130784539 * 254334759437558447285473794379851149704909518652787483218742953688839652629808625899275724704166143974219060563084105797059769646413671121 := rfl
  have hBridge31 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) = N3.frac (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875) (71755665215656199115317396506712573840287260837519786979743246473610475285020142162392214602664177881248850946510473869965750729817307661102857598219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (282130784539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (7252877595 : Int) * (7252877595 : Int) * (79597779584591641442521 : Int) = (52604233408052984025 : Int) * 282130784539 * 282130784539 := rfl
  have hBridge36 : (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) = N3.frac (52604233408052984025) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G026082F00LogY ^ 2) = (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogY) := pow_two q11EdgeS001G026082F00LogY
  have hBridge38 : (q11EdgeS001G026082F00LogY ^ 2) = N3.frac (52604233408052984025) (79597779584591641442521) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 79597779584591641442521 - (52604233408052984025 : Int) * 1) * (79597779584591641442521 : Int) = (79545175351183588458496 : Int) * 1 * 79597779584591641442521 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2)) = N3.frac (79545175351183588458496) (79597779584591641442521) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (71755665215656199115317396506712573840287260837519786979743246473610475285020142162392214602664177881248850946510473869965750729817307661102857598219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (79597779584591641442521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (71708243644589093924000415521219398192938509261319696362996617958630341691819412565432104321132593122619368720452970949664966484582932229515057823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (79545175351183588458496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 79597779584591641442521 * (71708243644589093924000415521219398192938509261319696362996617958630341691819412565432104321132593122619368720452970949664966484582932229515057823744 : Int) = (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 71755665215656199115317396506712573840287260837519786979743246473610475285020142162392214602664177881248850946510473869965750729817307661102857598219 * (79545175351183588458496 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))) = N3.frac (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875) (71708243644589093924000415521219398192938509261319696362996617958630341691819412565432104321132593122619368720452970949664966484582932229515057823744) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (71708243644589093924000415521219398192938509261319696362996617958630341691819412565432104321132593122619368720452970949664966484582932229515057823744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * (35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 : Int) = (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 1 * 71708243644589093924000415521219398192938509261319696362996617958630341691819412565432104321132593122619368720452970949664966484582932229515057823744 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2)))) = N3.frac (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875) (35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G026082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G026082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G026082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G026082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1157534648537 : Int) * 137438953472 - (144691831067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157534648536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (144691831067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1157534648536 : Int) = (1 : Int) * 1099511627776 * (144691831067 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) / q11EdgeS001G026082F00LogDown) = N3.frac (1) (1157534648536) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3569698470672292895283537668112052490117047264087483397830530170498203114463658752727212579269788302848038152759378103575507880 : Int) * 35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 - (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303) * (56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656 : Int) = (2897472355106932904371623303584054564327926241736797418006455402945102424921032305939979582997651012799079883524180796768821900067098642735223104385 : Int) * 69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 * 35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) = N3.frac (2897472355106932904371623303584054564327926241736797418006455402945102424921032305939979582997651012799079883524180796768821900067098642735223104385) (56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G026082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2897472355106932904371623303584054564327926241736797418006455402945102424921032305939979582997651012799079883524180796768821900067098642735223104385 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656) * (26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000 : Int) = (57248003852078952940823029605366219626737703585764134057773787011147210403595408299876979867586604617203196524066131651918790930605518275494634027599789916161140853 : Int) * 56342191435034288083143183623815241437308828705322618570925914110352411329286681301410939109461323167772361137498762889022473666458018180333259718656 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogK : Rat) * L2.lo)) = N3.frac (57248003852078952940823029605366219626737703585764134057773787011147210403595408299876979867586604617203196524066131651918790930605518275494634027599789916161140853) (26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3569698470672292895283537668112052490117047264087483397830530170498203114463658752727212579269788302848038152759378103575507880 : Int) * 35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 + (153686076881639133558923309202900986376124553260072438135149863550106261726778349518214932610631564975856868647724949412841796875 : Int) * 69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303) * (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) = (20282306485748530333982456816484442888591796494621403626319927992337310613420523139682194838972680778994287702103160006850604410719639386229081261945 : Int) * 69413823481516818754680513199423647129512414829065390521074658563956680057014315897954313745583388649802288789280231429660499303 * 35854121822294546962000207760609699096469254630659848181498308979315170845909706282716052160566296561309684360226485474832483242291466114757528911872 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) = N3.frac (20282306485748530333982456816484442888591796494621403626319927992337310613420523139682194838972680778994287702103160006850604410719639386229081261945) (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157534648536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((20282306485748530333982456816484442888591796494621403626319927992337310613420523139682194838972680778994287702103160006850604410719639386229081261945 : Int) * 1157534648536 + (1 : Int) * 394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592) * (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) = (20282306486089250450260664355941942604157534655158889452739152315232720964628020585631465584327568379953606466322312495097354158570728722102699313017 : Int) * 394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 * 1157534648536 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) / q11EdgeS001G026082F00LogDown)) = N3.frac (20282306486089250450260664355941942604157534655158889452739152315232720964628020585631465584327568379953606466322312495097354158570728722102699313017) (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G026082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((20282306486089250450260664355941942604157534655158889452739152315232720964628020585631465584327568379953606466322312495097354158570728722102699313017 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592) * (188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000 : Int) = (400736026964715138599926364198522628909193829379629327997959299442023535311897593778941281187125164471115161409769099992195317318867244377639994006662512177270498509 : Int) * 394395340045240016582002285366706690061161800937258329996481398772466879305006769109876573766229262174406527962491340223157315665206127262332818030592 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) / q11EdgeS001G026082F00LogDown)) + ((q11EdgeS001G026082F00LogK : Rat) * L2.hi)) = N3.frac (400736026964715138599926364198522628909193829379629327997959299442023535311897593778941281187125164471115161409769099992195317318867244377639994006662512177270498509) (188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342914006565 : Int) * 26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000 ≤ (57248003852078952940823029605366219626737703585764134057773787011147210403595408299876979867586604617203196524066131651918790930605518275494634027599789916161140853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22156305727633575934295021465966241861013016594738759852143037697267592578294591853785104008831864287977577428980851608177395887222589726499600993966548399243132928 rfl
  have hInt114 : (57248003852078952940823029605366219626737703585764134057773787011147210403595408299876979867586604617203196524066131651918790930605518275494634027599789916161140853 : Int) * 1099511627776 < ((2342914006565 : Int)+1) * 26866050450818199197360603153140660017637647965108212743246991210151868500369396830277890734415685256849461144208318180571781953076371278921728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4709744723184623263065581687174418156624631370369452891103953512884275922074804976492786725583820968871883715227466572394386065853781552422127006033451600756867071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogK : Rat) * L2.lo))) = N3.frac (2342914006565) 1099511627776 := root129_rdn_cert (2342914006565 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342914006567 : Int)-1) * 188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000 < (400736026964715138599926364198522628909193829379629327997959299442023535311897593778941281187125164471115161409769099992195317318867244377639994006662512177270498509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145667257653973593005208929723040490764676852319098281585411999365304144827263429816965651210438629741455898609370425882512404725007098039920617108107684293570985983 rfl
  have hInt118 : (400736026964715138599926364198522628909193829379629327997959299442023535311897593778941281187125164471115161409769099992195317318867244377639994006662512177270498509 : Int) * 1099511627776 ≤ (2342914006567 : Int) * 188062353155727394381524222071984620123463535755757489202728938471063079502585777811945235140909796797946228009458227264002473671534598952452096000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42395095501753801376315292348944129358786683436659207617316939105758934675322347994979583930471167056490329400087801381490068946527500912531478891892315706429014016 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) / q11EdgeS001G026082F00LogDown)) + ((q11EdgeS001G026082F00LogK : Rat) * L2.hi))) = N3.frac (2342914006567) 1099511627776 := root129_rup_cert (2342914006567 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G026082F00LogPositive.lo = N3.frac (2342914006565) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G026082F00LogPositive.hi = N3.frac (2342914006567) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342914006565 : Int) * 1099511627776 = (2342914006565 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogK : Rat) * L2.lo))) = q11EdgeS001G026082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342914006567 : Int) * 1099511627776 = (2342914006567 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F00LogY * q11EdgeS001G026082F00LogP6) / ((1 : Rat) - (q11EdgeS001G026082F00LogY ^ 2))))) + ((q11EdgeS001G026082F00LogUp - q11EdgeS001G026082F00LogDown) / q11EdgeS001G026082F00LogDown)) + ((q11EdgeS001G026082F00LogK : Rat) * L2.hi))) = q11EdgeS001G026082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G026082F00LogValue : QI := ⟨((2342914006565 : Rat) / 1099511627776), ((2342914006567 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F00LogValue_exact : logI q11EdgeS001G026082F00LogArgument = q11EdgeS001G026082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082F00LogArgument q11EdgeS001G026082F00LogK q11EdgeS001G026082F00LogPositive q11EdgeS001G026082F00LogValue q11EdgeS001G026082F00LogK_exact q11EdgeS001G026082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00LogArgument = N3.frac (211653171138611090638505816656424504984762361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (211653171138611090638505816656424504984762361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211653171138611090638505816656424504984762360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F00LogPositive.lo = N3.frac (2342914006565) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082F00LogPositive.hi = N3.frac (2342914006567) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082F00LogValue.lo = N3.frac (2342914006565) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082F00LogValue.hi = N3.frac (2342914006567) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2342914006565 : Int) * 1099511627776 = (2342914006565 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082F00LogPositive.lo = q11EdgeS001G026082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2342914006567 : Int) * 1099511627776 = (2342914006567 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082F00LogPositive.hi = q11EdgeS001G026082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082F00AtanMagnitude : Rat := ((4845519306388463300327 : Rat) / 194837539550000000000)
def q11EdgeS001G026082F00AtanReduced : Rat := ((194837539550000000000 : Rat) / 4845519306388463300327)
def q11EdgeS001G026082F00AtanRatio : Rat := ((194837539550000000000 : Rat) / 4845519306388463300327)
def q11EdgeS001G026082F00AtanDown : Rat := ((11052795723 : Rat) / 274877906944)
def q11EdgeS001G026082F00AtanUp : Rat := ((44211182893 : Rat) / 1099511627776)
def q11EdgeS001G026082F00AtanIndex : Nat := 0
theorem q11EdgeS001G026082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082F00AtanArgument = q11EdgeS001G026082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082F00AtanArgument = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (0 : Int) * 194837539550000000000 ≤ (4845519306388463300327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845519306388463300327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082F00AtanMagnitude = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845519306388463300327 : Int) * 194837539550000000000 = (4845519306388463300327 : Int) * 194837539550000000000 := rfl
  have hBridge11 : q11EdgeS001G026082F00AtanArgument = q11EdgeS001G026082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082F00AtanMagnitude = q11EdgeS001G026082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G026082F00AtanMagnitude = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (1 : Int) * 194837539550000000000 < (4845519306388463300327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650681766838463300326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 194837539550000000000 * (4845519306388463300327 : Int) = (194837539550000000000 : Int) * 1 * (4845519306388463300327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082F00AtanMagnitude) = N3.frac (194837539550000000000) (4845519306388463300327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082F00AtanReduced = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hInt14 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (194837539550000000000 : Int) * 4845519306388463300327 = (194837539550000000000 : Int) * 4845519306388463300327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082F00AtanMagnitude) = q11EdgeS001G026082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082F00AtanIndex_exact : atIdx q11EdgeS001G026082F00AtanReduced = q11EdgeS001G026082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G026082F00AtanReduced = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4845519306388463300327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4845519306388463300326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (194837539550000000000 : Int) * 8 < (1 : Int) * 4845519306388463300327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3286818989988463300326 rfl
  have hBridge13 : q11EdgeS001G026082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082F00AtanIndex]
theorem q11EdgeS001G026082F00AtanRatio_exact : (q11EdgeS001G026082F00AtanReduced - (q11EdgeS001G026082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082F00AtanReduced * ((q11EdgeS001G026082F00AtanIndex : Rat) / 4)) = q11EdgeS001G026082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G026082F00AtanReduced = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((194837539550000000000 : Int) * 1 - (0 : Int) * 4845519306388463300327) * (4845519306388463300327 : Int) = (194837539550000000000 : Int) * 4845519306388463300327 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082F00AtanReduced - ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (194837539550000000000) (4845519306388463300327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194837539550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4845519306388463300327 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082F00AtanReduced * ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082F00AtanReduced * ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (194837539550000000000 : Int) * 1 * (4845519306388463300327 : Int) = (194837539550000000000 : Int) * 4845519306388463300327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F00AtanReduced - ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F00AtanReduced * ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (194837539550000000000) (4845519306388463300327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082F00AtanRatio = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hInt35 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4845519306388463300327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (194837539550000000000 : Int) * 4845519306388463300327 = (194837539550000000000 : Int) * 4845519306388463300327 := rfl
  have hBridge38 : ((q11EdgeS001G026082F00AtanReduced - ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F00AtanReduced * ((q11EdgeS001G026082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082F00AtanDown_exact : rdn q11EdgeS001G026082F00AtanRatio = q11EdgeS001G026082F00AtanDown := by
  have hBridge1 : q11EdgeS001G026082F00AtanRatio = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hInt2 : 0 < (4845519306388463300327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44211182892 : Int) * 4845519306388463300327 ≤ (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033943571213079594316 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 < ((44211182892 : Int)+1) * 4845519306388463300327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3811575735175383706010 rfl
  have hBridge5 : (rdn q11EdgeS001G026082F00AtanRatio) = N3.frac (44211182892) 1099511627776 := root129_rdn_cert (44211182892 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44211182892 : Int) * 274877906944 = (11052795723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082F00AtanRatio) = q11EdgeS001G026082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082F00AtanUp_exact : rup q11EdgeS001G026082F00AtanRatio = q11EdgeS001G026082F00AtanUp := by
  have hBridge1 : q11EdgeS001G026082F00AtanRatio = N3.frac (194837539550000000000) (4845519306388463300327) := rfl
  have hInt2 : 0 < (4845519306388463300327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44211182893 : Int)-1) * 4845519306388463300327 < (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033943571213079594315 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 ≤ (44211182893 : Int) * 4845519306388463300327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3811575735175383706011 rfl
  have hBridge5 : (rup q11EdgeS001G026082F00AtanRatio) = N3.frac (44211182893) 1099511627776 := root129_rup_cert (44211182893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F00AtanUp = N3.frac (44211182893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44211182893 : Int) * 1099511627776 = (44211182893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082F00AtanRatio) = q11EdgeS001G026082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082F00AtanH0 : Rat := ((947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877 : Rat) / (385 * 2 ^ 380))
def q11EdgeS001G026082F00AtanH1 : Rat := ((12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS001G026082F00AtanH2 : Rat := ((33176343552541819892671568438757872837777566880644988905591144508620517 : Rat) / (385 * 2 ^ 228))
def q11EdgeS001G026082F00AtanH3 : Rat := ((62720031123095466643930239476514558961092436311 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G026082F00AtanH4 : Rat := ((830037022345408253775935 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G026082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F00AtanP1 : Rat := ((122164293294367092729 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G026082F00AtanP2 : Rat := ((14924114556112144618059436475723684667441 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G026082F00AtanP3 : Rat := ((1823193907791617189416268437542556025835708726095160374136489 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G026082F00AtanP4 : Rat := ((222729195283958395389528369176370062844354625218203708121888200118839190765488481 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G026082F00AtanP5 : Rat := ((27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G026082F00AtanP6 : Rat := ((3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G026082F00AtanH6_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 6 0 = q11EdgeS001G026082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082F00AtanH5_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 5 1 = q11EdgeS001G026082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-122164293294367092729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH6)) = q11EdgeS001G026082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 5 0 q11EdgeS001G026082F00AtanH6 q11EdgeS001G026082F00AtanH5 q11EdgeS001G026082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_22df5f89f5370995 : q11EdgeS001G026082F00AtanH4 = N3.frac (830037022345408253775935) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanH4_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 4 2 = q11EdgeS001G026082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH4 = N3.frac (830037022345408253775935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_22df5f89f5370995
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122164293294367092729 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-122164293294367092729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH5) = N3.frac (-122164293294367092729) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-122164293294367092729 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830037022345408253775935 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH5)) = N3.frac (830037022345408253775935) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830037022345408253775935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830037022345408253775935 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH5)) = q11EdgeS001G026082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 4 1 q11EdgeS001G026082F00AtanH5 q11EdgeS001G026082F00AtanH4 q11EdgeS001G026082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_689a99daccdc98a9 : q11EdgeS001G026082F00AtanH3 = N3.frac (62720031123095466643930239476514558961092436311) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanH3_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 3 3 = q11EdgeS001G026082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH3 = N3.frac (62720031123095466643930239476514558961092436311) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_689a99daccdc98a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH4 = N3.frac (830037022345408253775935) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_22df5f89f5370995
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-122164293294367092729 : Int) * (830037022345408253775935 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-11266765138109731804906168466175291392630735 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH4) = N3.frac (-11266765138109731804906168466175291392630735) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-11266765138109731804906168466175291392630735 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62720031123095466643930239476514558961092436311 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH4)) = N3.frac (62720031123095466643930239476514558961092436311) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62720031123095466643930239476514558961092436311 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62720031123095466643930239476514558961092436311 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH4)) = q11EdgeS001G026082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 3 2 q11EdgeS001G026082F00AtanH4 q11EdgeS001G026082F00AtanH3 q11EdgeS001G026082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_aff4d686eac9e6c0 : q11EdgeS001G026082F00AtanH2 = N3.frac (33176343552541819892671568438757872837777566880644988905591144508620517) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanH2_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 2 4 = q11EdgeS001G026082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH2 = N3.frac (33176343552541819892671568438757872837777566880644988905591144508620517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aff4d686eac9e6c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH3 = N3.frac (62720031123095466643930239476514558961092436311) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_689a99daccdc98a9
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-122164293294367092729 : Int) * (62720031123095466643930239476514558961092436311 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-7662148277553666871638829690062430428679009584999278225700663682719 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH3) = N3.frac (-7662148277553666871638829690062430428679009584999278225700663682719) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-7662148277553666871638829690062430428679009584999278225700663682719 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33176343552541819892671568438757872837777566880644988905591144508620517 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH3)) = N3.frac (33176343552541819892671568438757872837777566880644988905591144508620517) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33176343552541819892671568438757872837777566880644988905591144508620517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33176343552541819892671568438757872837777566880644988905591144508620517 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH3)) = q11EdgeS001G026082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 2 3 q11EdgeS001G026082F00AtanH3 q11EdgeS001G026082F00AtanH2 q11EdgeS001G026082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_022d72a343186989 : q11EdgeS001G026082F00AtanH1 = N3.frac (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanH1_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 1 5 = q11EdgeS001G026082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH1 = N3.frac (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_022d72a343186989
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH2 = N3.frac (33176343552541819892671568438757872837777566880644988905591144508620517) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_aff4d686eac9e6c0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-122164293294367092729 : Int) * (33176343552541819892671568438757872837777566880644988905591144508620517 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-4052964564187403579061797219518437747564708660451069857875208640457782526729815867610920893 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH2) = N3.frac (-4052964564187403579061797219518437747564708660451069857875208640457782526729815867610920893) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-4052964564187403579061797219518437747564708660451069857875208640457782526729815867610920893 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH2)) = N3.frac (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH2)) = q11EdgeS001G026082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 1 4 q11EdgeS001G026082F00AtanH2 q11EdgeS001G026082F00AtanH1 q11EdgeS001G026082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_104e77527f8d72d3 : q11EdgeS001G026082F00AtanH0 = N3.frac (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanH0_exact : hsum (-q11EdgeS001G026082F00AtanDown ^ 2) 0 6 = q11EdgeS001G026082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge8 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (-122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F00AtanH0 = N3.frac (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_104e77527f8d72d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F00AtanH1 = N3.frac (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_022d72a343186989
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-122164293294367092729 : Int) * (12535982720527872080676440048943214158834351179000814094344999542101615458961964662486895073481 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-510483156601228289157682024312521650598154878881749362773191762407570740476415901410883901434430147925224931939883 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH1) = N3.frac (-510483156601228289157682024312521650598154878881749362773191762407570740476415901410883901434430147925224931939883) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-510483156601228289157682024312521650598154878881749362773191762407570740476415901410883901434430147925224931939883 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH1)) = N3.frac (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F00AtanDown ^ 2)) * q11EdgeS001G026082F00AtanH1)) = q11EdgeS001G026082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F00AtanDown ^ 2) 0 5 q11EdgeS001G026082F00AtanH1 q11EdgeS001G026082F00AtanH0 q11EdgeS001G026082F00AtanH1_exact hBridge33
theorem q11EdgeS001G026082F00AtanP0_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f35d51a6459ac814 : q11EdgeS001G026082F00AtanP1 = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP1_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP1 = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f35d51a6459ac814
  have hBridge2 : q11EdgeS001G026082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP0 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122164293294367092729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (122164293294367092729 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP0 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 0 q11EdgeS001G026082F00AtanP0 q11EdgeS001G026082F00AtanP1 q11EdgeS001G026082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2e25422e86d7f276 : q11EdgeS001G026082F00AtanP2 = N3.frac (14924114556112144618059436475723684667441) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP2_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP2 = N3.frac (14924114556112144618059436475723684667441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e25422e86d7f276
  have hBridge2 : q11EdgeS001G026082F00AtanP1 = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f35d51a6459ac814
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122164293294367092729 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (14924114556112144618059436475723684667441 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP1 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (14924114556112144618059436475723684667441) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14924114556112144618059436475723684667441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (14924114556112144618059436475723684667441 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP1 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 1 q11EdgeS001G026082F00AtanP1 q11EdgeS001G026082F00AtanP2 q11EdgeS001G026082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f200f0167953463c : q11EdgeS001G026082F00AtanP3 = N3.frac (1823193907791617189416268437542556025835708726095160374136489) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP3_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP3 = N3.frac (1823193907791617189416268437542556025835708726095160374136489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f200f0167953463c
  have hBridge2 : q11EdgeS001G026082F00AtanP2 = N3.frac (14924114556112144618059436475723684667441) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_2e25422e86d7f276
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14924114556112144618059436475723684667441 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1823193907791617189416268437542556025835708726095160374136489 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP2 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (1823193907791617189416268437542556025835708726095160374136489) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1823193907791617189416268437542556025835708726095160374136489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1823193907791617189416268437542556025835708726095160374136489 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP2 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 2 q11EdgeS001G026082F00AtanP2 q11EdgeS001G026082F00AtanP3 q11EdgeS001G026082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d753f889d995d178 : q11EdgeS001G026082F00AtanP4 = N3.frac (222729195283958395389528369176370062844354625218203708121888200118839190765488481) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP4_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP4 = N3.frac (222729195283958395389528369176370062844354625218203708121888200118839190765488481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d753f889d995d178
  have hBridge2 : q11EdgeS001G026082F00AtanP3 = N3.frac (1823193907791617189416268437542556025835708726095160374136489) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f200f0167953463c
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1823193907791617189416268437542556025835708726095160374136489 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (222729195283958395389528369176370062844354625218203708121888200118839190765488481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP3 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (222729195283958395389528369176370062844354625218203708121888200118839190765488481) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222729195283958395389528369176370062844354625218203708121888200118839190765488481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (222729195283958395389528369176370062844354625218203708121888200118839190765488481 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP3 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 3 q11EdgeS001G026082F00AtanP3 q11EdgeS001G026082F00AtanP4 q11EdgeS001G026082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5110d776053a7935 : q11EdgeS001G026082F00AtanP5 = N3.frac (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP5_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP5 = N3.frac (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5110d776053a7935
  have hBridge2 : q11EdgeS001G026082F00AtanP4 = N3.frac (222729195283958395389528369176370062844354625218203708121888200118839190765488481) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d753f889d995d178
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222729195283958395389528369176370062844354625218203708121888200118839190765488481 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP4 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP4 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 4 q11EdgeS001G026082F00AtanP4 q11EdgeS001G026082F00AtanP5 q11EdgeS001G026082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_77bd3adcaa93b8cf : q11EdgeS001G026082F00AtanP6 = N3.frac (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanP6_exact : (q11EdgeS001G026082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G026082F00AtanP6 = N3.frac (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_77bd3adcaa93b8cf
  have hBridge2 : q11EdgeS001G026082F00AtanP5 = N3.frac (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5110d776053a7935
  have hBridge3 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11052795723 : Int) * (11052795723 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (122164293294367092729 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F00AtanDown ^ 2) = (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanDown) := pow_two q11EdgeS001G026082F00AtanDown
  have hBridge10 : (q11EdgeS001G026082F00AtanDown ^ 2) = N3.frac (122164293294367092729) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27209554737887857295784723285681584558662823475985522188455842600088019959511273968912801179508354649 : Int) * (122164293294367092729 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F00AtanP5 * (q11EdgeS001G026082F00AtanDown ^ 2)) = N3.frac (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F00AtanP5 * (q11EdgeS001G026082F00AtanDown ^ 2)) = q11EdgeS001G026082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F00AtanDown ^ 2) 5 q11EdgeS001G026082F00AtanP5 q11EdgeS001G026082F00AtanP6 q11EdgeS001G026082F00AtanP5_exact hBridge19
def q11EdgeS001G026082F00AtanSeries : QI := ⟨((10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Rat) / (5005 * 2 ^ 494)), ((10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G026082F00AtanShifted : QI := ⟨((10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Rat) / (5005 * 2 ^ 494)), ((10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Rat) / (5005 * 2 ^ 494))⟩
def q11EdgeS001G026082F00AtanPositive : QI := ⟨((7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Rat) / (95462799072265625 * 2 ^ 494)), ((7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Rat) / (95462799072265625 * 2 ^ 494))⟩
def q11EdgeS001G026082F00AtanValue : QI := ⟨((841460723767 : Rat) / 549755813888), ((105182590471 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4635896f3903544c : q11EdgeS001G026082F00AtanSeries.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0a07d9d662ee326a : q11EdgeS001G026082F00AtanSeries.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanSeries_exact : atser q11EdgeS001G026082F00AtanRatio = q11EdgeS001G026082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082F00AtanRatio q11EdgeS001G026082F00AtanDown q11EdgeS001G026082F00AtanUp q11EdgeS001G026082F00AtanH0 q11EdgeS001G026082F00AtanP6 q11EdgeS001G026082F00AtanSeries
    q11EdgeS001G026082F00AtanDown_exact q11EdgeS001G026082F00AtanUp_exact q11EdgeS001G026082F00AtanH0_exact q11EdgeS001G026082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00AtanDown = N3.frac (11052795723) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G026082F00AtanUp = N3.frac (44211182893) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082F00AtanH0 = N3.frac (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_104e77527f8d72d3
  have hBridge7 : q11EdgeS001G026082F00AtanP6 = N3.frac (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_77bd3adcaa93b8cf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11052795723 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11052795723 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11052795723 : Int) * (947600290944140927756306720385393185534133071316693061084732618277255109386175214435744897856733852458984261084817877 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (10473632442860956478214158905351830712745011481161999044061110423893436901203414565444009065349979791207974273842590371139540071 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) = N3.frac (10473632442860956478214158905351830712745011481161999044061110423893436901203414565444009065349979791207974273842590371139540071) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11052795723 : Int) * (3324036025408467922467068778587308620986597415075127694788909087669702728105522044924994344672082641411824564592401247121 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) = N3.frac (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat)) = N3.frac (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((10473632442860956478214158905351830712745011481161999044061110423893436901203414565444009065349979791207974273842590371139540071 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) - ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat))) = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((10473632442860956478214158905351830712745011481161999044061110423893436901203414565444009065349979791207974273842590371139540071 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (36739891164732633581426713404316638708121691949665227108641703752031522349886145950829191348590782856499157229153229742478854863483 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10287748806829042733834750404043959070349068452097572343828183866434060531736376733637258531012778083545763873752562099064901666556918050454988725023483 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) + ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat))) = N3.frac (10287748806829042733834750404043959070349068452097572343828183866434060531736376733637258531012778083545763873752562099064901666556918050454988725023483) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((44211182893 : Int) * 274877906944 - (11052795723 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G026082F00AtanUp - q11EdgeS001G026082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((10287748806829042733834750404043959070349068452097572343828183866434060531736376733637258531012778083545763873752562099064901666556918050454988725023483 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 494 : Nat) : Int)) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) + ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F00AtanUp - q11EdgeS001G026082F00AtanDown)) = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082F00AtanSeries.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4635896f3903544c
  have hBridge52 : q11EdgeS001G026082F00AtanSeries.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a07d9d662ee326a
  have hInt53 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) - ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat))) = q11EdgeS001G026082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanH0) + ((q11EdgeS001G026082F00AtanDown * q11EdgeS001G026082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F00AtanUp - q11EdgeS001G026082F00AtanDown)) = q11EdgeS001G026082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_918c23841d6003b7 : q11EdgeS001G026082F00AtanShifted.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_441f01bed5baaa15 : q11EdgeS001G026082F00AtanShifted.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanShifted_exact : atanS q11EdgeS001G026082F00AtanReduced = q11EdgeS001G026082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082F00AtanReduced q11EdgeS001G026082F00AtanRatio q11EdgeS001G026082F00AtanIndex q11EdgeS001G026082F00AtanSeries q11EdgeS001G026082F00AtanShifted
    q11EdgeS001G026082F00AtanIndex_exact q11EdgeS001G026082F00AtanRatio_exact q11EdgeS001G026082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00AtanSeries.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4635896f3903544c
  have hBridge5 : q11EdgeS001G026082F00AtanSeries.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0a07d9d662ee326a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082F00AtanSeries.lo) = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) + (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * 1) * (((5005 * 2 ^ 494 : Nat) : Int) : Int) = (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * 1 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082F00AtanSeries.hi) = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082F00AtanShifted.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_918c23841d6003b7
  have hBridge17 : q11EdgeS001G026082F00AtanShifted.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_441f01bed5baaa15
  have hInt18 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082F00AtanSeries.lo) = q11EdgeS001G026082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) = (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082F00AtanSeries.hi) = q11EdgeS001G026082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_154b7de492ab46c7 : q11EdgeS001G026082F00AtanPositive.lo = N3.frac (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9a06cb0e4a414e9f : q11EdgeS001G026082F00AtanPositive.hi = N3.frac (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G026082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F00AtanPositive_exact : atanP q11EdgeS001G026082F00AtanMagnitude = q11EdgeS001G026082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082F00AtanMagnitude q11EdgeS001G026082F00AtanReduced q11EdgeS001G026082F00AtanShifted q11EdgeS001G026082F00AtanPositive
    q11EdgeS001G026082F00AtanReduced_exact q11EdgeS001G026082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00AtanMagnitude = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (1 : Int) * 194837539550000000000 < (4845519306388463300327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4650681766838463300326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082F00AtanShifted.lo = N3.frac (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_918c23841d6003b7
  have hBridge24 : q11EdgeS001G026082F00AtanShifted.hi = N3.frac (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403) (((5005 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_441f01bed5baaa15
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10287748807061863714001119203224718472491754064541730744483545587503427472337919110405742153812623600910396619072985549985820848672587854048666571633403 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Int) * 100000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F00AtanShifted.hi) = N3.frac (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 494 : Nat) : Int) - (10287748806829042705545034207199831212650499130773760538574481065191835658082264844572986321600445701407286535337659299560550600108931148746270480141573 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) = (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Int) * 200000000000000000000 * ((5005 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F00AtanShifted.lo) = N3.frac (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082F00AtanPositive.lo = N3.frac (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_154b7de492ab46c7
  have hBridge46 : q11EdgeS001G026082F00AtanPositive.hi = N3.frac (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a06cb0e4a414e9f
  have hInt47 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F00AtanShifted.hi) = q11EdgeS001G026082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) = (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F00AtanShifted.lo) = q11EdgeS001G026082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082F00AtanValue_exact : atanI q11EdgeS001G026082F00AtanArgument = q11EdgeS001G026082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082F00AtanArgument q11EdgeS001G026082F00AtanMagnitude q11EdgeS001G026082F00AtanPositive q11EdgeS001G026082F00AtanValue
    q11EdgeS001G026082F00AtanMagnitude_exact q11EdgeS001G026082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00AtanArgument = N3.frac (4845519306388463300327) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (0 : Int) * 194837539550000000000 ≤ (4845519306388463300327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4845519306388463300327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F00AtanPositive.lo = N3.frac (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_154b7de492ab46c7
  have hBridge10 : q11EdgeS001G026082F00AtanPositive.hi = N3.frac (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399) (((95462799072265625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9a06cb0e4a414e9f
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1682921447534 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) ≤ (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 151738096080540481602805824633470215709724469062225154839744253753012138038493632496769207827830795027962572255848211805758367024454522832159937325709442032894738432 rfl
  have hInt13 : (7473362368733927137337295267899716785521609180441936806508411997170057472844268716656246185183617880633883337424612418390328994915283731292983087384876586113865150257 : Int) * 1099511627776 < ((1682921447534 : Int)+1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4730871745898066117792473592589903959375192313449706285800905928411045847209296032722647056494912116114204237201226834316653232436432310904709541074290557967105261567 rfl
  have hBridge14 : (rdn q11EdgeS001G026082F00AtanPositive.lo) = N3.frac (1682921447534) 1099511627776 := root129_rdn_cert (1682921447534 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1682921447536 : Int)-1) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) < (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151738716201320973788449468263368755646574166390048897973059578290262712118631145838927054049903412073005592352780468930389709756088643127550173558469607343075098623 rfl
  have hInt17 : (7473362368738367845683395729295753450641412247865119759497275464335935760537882853679904377793347160600283269159268702114612641015556333110936379427053876422686216399 : Int) * 1099511627776 ≤ (1682921447536 : Int) * ((95462799072265625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4730871125777285625606829948960005419438342616121882542667590603873795273129158519380489210272839499069161217104294577192021889704798190609319304841530392656924901376 rfl
  have hBridge18 : (rup q11EdgeS001G026082F00AtanPositive.hi) = N3.frac (1682921447536) 1099511627776 := root129_rup_cert (1682921447536 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082F00AtanValue.lo = N3.frac (841460723767) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082F00AtanValue.hi = N3.frac (105182590471) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682921447534 : Int) * 549755813888 = (841460723767 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082F00AtanPositive.lo) = q11EdgeS001G026082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682921447536 : Int) * 68719476736 = (105182590471 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082F00AtanPositive.hi) = q11EdgeS001G026082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082F00 : EV := ⟨⟨((101212585563 : Rat) / 274877906944), ((25303146391 : Rat) / 68719476736)⟩, ⟨((2342914006565 : Rat) / 2199023255552), ((2342914006567 : Rat) / 2199023255552)⟩, ⟨((841460723767 : Rat) / 549755813888), ((105182590471 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G026082F00AtU_exact : edge q11EdgeS001G026082F00U q11EdgeS001G026082Y = q11EdgeS001G026082F00 := by
  refine q11Edge082_exact q11EdgeS001G026082F00U q11EdgeS001G026082Y q11EdgeS001G026082F00LogArgument q11EdgeS001G026082F00AtanArgument q11EdgeS001G026082F00LogValue q11EdgeS001G026082F00AtanValue q11EdgeS001G026082F00
    q11EdgeS001G026082F00LogArgument_exact q11EdgeS001G026082F00AtanArgument_exact q11EdgeS001G026082F00LogValue_exact q11EdgeS001G026082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F00U = N3.frac (14536557919165389900981) (5013030071942223845000) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (5013030071942223845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5013030071942223844999 rfl
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (14536557919165389900981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14536557919165389900981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082F00LogValue.lo = N3.frac (2342914006565) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082F00LogValue.hi = N3.frac (2342914006567) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2342914006565 : Int) * (2199023255552 : Int) = (2342914006565 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) = N3.frac (2342914006565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2342914006567 : Int) * (2199023255552 : Int) = (2342914006567 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) = N3.frac (2342914006567) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082F00AtanValue.lo = N3.frac (841460723767) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082F00AtanValue.hi = N3.frac (105182590471) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2342914006565 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143890751013 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) - (1 : Rat)) = N3.frac (143890751013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14536557919165389900981 : Int) * (143890751013 : Int) * (11023769708982465851282623037440000 : Int) = (2091676236132680499009121795443753 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) - (1 : Rat))) = N3.frac (2091676236132680499009121795443753) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (841460723767 : Int) * (4306160042571275723157274624 : Int) = (768506892406521035085234375 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.lo) = N3.frac (768506892406521035085234375) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2091676236132680499009121795443753 : Int) * 4306160042571275723157274624 + (768506892406521035085234375 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (4059053880693374348827321795443753 : Int) * 11023769708982465851282623037440000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.lo)) = N3.frac (4059053880693374348827321795443753) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2342914006567 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (143890751015 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) - (1 : Rat)) = N3.frac (143890751015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14536557919165389900981 : Int) * (143890751015 : Int) * (2204753941796493170256524607488000 : Int) = (418335247232350722969490515049143 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) - (1 : Rat))) = N3.frac (418335247232350722969490515049143) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538270005321409465394659328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (105182590471 : Int) * (538270005321409465394659328 : Int) = (96063361550929292006484375 : Int) * 1002606014388444769 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.hi) = N3.frac (96063361550929292006484375) (538270005321409465394659328) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538270005321409465394659328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((418335247232350722969490515049143 : Int) * 538270005321409465394659328 + (96063361550929292006484375 : Int) * 2204753941796493170256524607488000) * (2204753941796493170256524607488000 : Int) = (811810776144957103028050515049143 : Int) * 2204753941796493170256524607488000 * 538270005321409465394659328 := rfl
  have hBridge77 : ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.hi)) = N3.frac (811810776144957103028050515049143) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (404850342252 : Int) * 11023769708982465851282623037440000 ≤ (4059053880693374348827321795443753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2879991258580154163039951365603328 rfl
  have hInt80 : (4059053880693374348827321795443753 : Int) * 1099511627776 < ((404850342252 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8143778450402311688242671671836671 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.lo))) = N3.frac (404850342252) 1099511627776 := root129_rdn_cert (404850342252 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2204753941796493170256524607488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((404850342256 : Int)-1) * 2204753941796493170256524607488000 < (811810776144957103028050515049143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 869124946941186901292068758355967 rfl
  have hInt84 : (811810776144957103028050515049143 : Int) * 1099511627776 ≤ (404850342256 : Int) * 2204753941796493170256524607488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1335628994855306268964455849132032 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.hi))) = N3.frac (404850342256) 1099511627776 := root129_rup_cert (404850342256 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082F00.g.lo = N3.frac (101212585563) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (404850342252 : Int) * 274877906944 = (101212585563 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.lo))) = q11EdgeS001G026082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082F00.g.hi = N3.frac (25303146391) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (404850342256 : Int) * 68719476736 = (25303146391 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F00AtanValue.hi))) = q11EdgeS001G026082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082F00.l.lo = N3.frac (2342914006565) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2342914006565 : Int) * 2199023255552 = (2342914006565 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.lo) = q11EdgeS001G026082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082F00.l.hi = N3.frac (2342914006567) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2342914006567 : Int) * 2199023255552 = (2342914006567 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F00LogValue.hi) = q11EdgeS001G026082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082F00.a.lo = N3.frac (841460723767) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841460723767 : Int) * 549755813888 = (841460723767 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082F00AtanValue.lo = q11EdgeS001G026082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082F00.a.hi = N3.frac (105182590471) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (105182590471 : Int) * 68719476736 = (105182590471 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G026082F00AtanValue.hi = q11EdgeS001G026082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082F00_exact : edge (q11EdgeS001G026082X + frequencyEdge 0) q11EdgeS001G026082Y = q11EdgeS001G026082F00 := by
  rw [q11EdgeS001G026082F00U_exact]
  exact q11EdgeS001G026082F00AtU_exact

end Li2Lean.P0.Q11Data
end
