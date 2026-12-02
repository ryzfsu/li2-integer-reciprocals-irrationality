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
def q11EdgeS001G026082E0U : Rat := ((12030042883194277978481 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082E0LogArgument : Rat := ((145063586772854376841558206334368663899067361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082E0AtanArgument : Rat := ((12030042883194277978481 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082E0U_exact : q11EdgeS001G026082X = q11EdgeS001G026082E0U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082E0U = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030042883194277978481 : Int) * 5013030071942223845000 = (12030042883194277978481 : Int) * 5013030071942223845000 := rfl
  have hBridge6 : q11EdgeS001G026082X = q11EdgeS001G026082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G026082E0LogArgument_exact : q11EdgeS001G026082E0U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082E0LogArgument := by
  have hBridge1 : q11EdgeS001G026082E0U = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12030042883194277978481 : Int) * (12030042883194277978481 : Int) * (25130470502197057979084271764086584025000000 : Int) = (144721931771493296513735706334368663899067361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082E0U * q11EdgeS001G026082E0U) = N3.frac (144721931771493296513735706334368663899067361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0U ^ 2) = (q11EdgeS001G026082E0U * q11EdgeS001G026082E0U) := pow_two q11EdgeS001G026082E0U
  have hBridge8 : (q11EdgeS001G026082E0U ^ 2) = N3.frac (144721931771493296513735706334368663899067361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144721931771493296513735706334368663899067361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082E0U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082E0LogArgument = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 = (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082E0U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082E0AtanArgument_exact : q11EdgeS001G026082E0U / q11EdgeS001G026082Y = q11EdgeS001G026082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G026082E0U = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12030042883194277978481 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (12030042883194277978481 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082E0U / q11EdgeS001G026082Y) = N3.frac (12030042883194277978481) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082E0AtanArgument = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12030042883194277978481 : Int) * 584512618650000000000 = (12030042883194277978481 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082E0U / q11EdgeS001G026082Y) = q11EdgeS001G026082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082E0LogK : Int := 3
def q11EdgeS001G026082E0LogDown : Rat := ((793355124457 : Rat) / 1099511627776)
def q11EdgeS001G026082E0LogUp : Rat := ((396677562229 : Rat) / 549755813888)
def q11EdgeS001G026082E0LogY : Rat := ((-306156503319 : Rat) / 1892866752233)
theorem q11EdgeS001G026082E0LogK_exact : logRed q11EdgeS001G026082E0LogArgument = q11EdgeS001G026082E0LogK := by
  have hBridge1 : q11EdgeS001G026082E0LogArgument = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-8052834785150859418590931598033339735393759 : Int) * 145063586772854376841558206334368663899067361 + (46484330546897761368933138253754098029058008 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082E0LogArgument.num = (145063586772854376841558206334368663899067361 : Int) ∧ q11EdgeS001G026082E0LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-8052834785150859418590931598033339735393759) (46484330546897761368933138253754098029058008) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145063586772854376841558206334368663899067361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145063586772854376841558206334368663899067361 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145063586772854376841558206334368663899067361 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100521882008788231916337087056346336100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145063586772854376841558206334368663899067361 : Int) * 1 * (100521882008788231916337087056346336100000000 : Int) = (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082E0LogArgument / pow2z (2 : Int)) = N3.frac (145063586772854376841558206334368663899067361) (100521882008788231916337087056346336100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100521882008788231916337087056346336100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100521882008788231916337087056346336099999999 rfl
  have hInt41 : (4 : Int) * 100521882008788231916337087056346336100000000 < (145063586772854376841558206334368663899067361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33103232283410202859326270777720647297202082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G026082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145063586772854376841558206334368663899067361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G026082E0LogDown_exact : rdn (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK) = q11EdgeS001G026082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogArgument = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201043764017576463832674174112692672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145063586772854376841558206334368663899067361 : Int) * 1 * (201043764017576463832674174112692672200000000 : Int) = (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK) = N3.frac (145063586772854376841558206334368663899067361) (201043764017576463832674174112692672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201043764017576463832674174112692672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793355124457 : Int) * 201043764017576463832674174112692672200000000 ≤ (145063586772854376841558206334368663899067361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178024851382602464647581280326897065982619136 rfl
  have hInt18 : (145063586772854376841558206334368663899067361 : Int) * 1099511627776 < ((793355124457 : Int)+1) * 201043764017576463832674174112692672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23018912634973999185092893785795606217380863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK)) = N3.frac (793355124457) 1099511627776 := root129_rdn_cert (793355124457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082E0LogDown = N3.frac (793355124457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793355124457 : Int) * 1099511627776 = (793355124457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK)) = q11EdgeS001G026082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082E0LogUp_exact : rup (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK) = q11EdgeS001G026082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G026082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G026082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogArgument = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201043764017576463832674174112692672200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145063586772854376841558206334368663899067361 : Int) * 1 * (201043764017576463832674174112692672200000000 : Int) = (145063586772854376841558206334368663899067361 : Int) * 25130470502197057979084271764086584025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK) = N3.frac (145063586772854376841558206334368663899067361) (201043764017576463832674174112692672200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201043764017576463832674174112692672200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793355124458 : Int)-1) * 201043764017576463832674174112692672200000000 < (145063586772854376841558206334368663899067361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178024851382602464647581280326897065982619135 rfl
  have hInt18 : (145063586772854376841558206334368663899067361 : Int) * 1099511627776 ≤ (793355124458 : Int) * 201043764017576463832674174112692672200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23018912634973999185092893785795606217380864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK)) = N3.frac (793355124458) 1099511627776 := root129_rup_cert (793355124458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082E0LogUp = N3.frac (396677562229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793355124458 : Int) * 549755813888 = (396677562229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082E0LogArgument / pow2z q11EdgeS001G026082E0LogK)) = q11EdgeS001G026082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082E0LogY_exact : logCoordinate q11EdgeS001G026082E0LogDown = q11EdgeS001G026082E0LogY := by
  have hBridge1 : q11EdgeS001G026082E0LogDown = N3.frac (793355124457) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793355124457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306156503319 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082E0LogDown - (1 : Rat)) = N3.frac (-306156503319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793355124457 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892866752233 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082E0LogDown + (1 : Rat)) = N3.frac (1892866752233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306156503319 : Int) * 1099511627776 * (1892866752233 : Int) = (-306156503319 : Int) * 1099511627776 * (1892866752233 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082E0LogDown - (1 : Rat)) / (q11EdgeS001G026082E0LogDown + (1 : Rat))) = N3.frac (-306156503319) (1892866752233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082E0LogDown = ((q11EdgeS001G026082E0LogDown - (1 : Rat)) / (q11EdgeS001G026082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082E0LogDown = N3.frac (-306156503319) (1892866752233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt23 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306156503319 : Int) * 1892866752233 = (-306156503319 : Int) * 1892866752233 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082E0LogDown = q11EdgeS001G026082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082E0LogH0 : Rat := ((229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108 : Rat) / 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865)
def q11EdgeS001G026082E0LogH1 : Rat := ((64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089 : Rat) / 190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355)
def q11EdgeS001G026082E0LogH2 : Rat := ((3609249443691103492798190686659232574170812244591549866035933829005182817888 : Rat) / 17708467860896038098102197166752305400693015377641627420729583360540505894065)
def q11EdgeS001G026082E0LogH3 : Rat := ((144147169372431520302935109152670036995145675867415 : Rat) / 988486852350156497838011599701277234469626188347117)
def q11EdgeS001G026082E0LogH4 : Rat := ((40255976199520811237491028 : Rat) / 354711509629201435638142611)
def q11EdgeS001G026082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082E0LogP1 : Rat := ((93731804524516858015761 : Rat) / 3582944541709105410486289)
def q11EdgeS001G026082E0LogP2 : Rat := ((8785651179422238935576212268413984398124409121 : Rat) / 12837491588963071400493657138977626421683456991521)
def q11EdgeS001G026082E0LogP3 : Rat := ((823494938970196285403615825457948162897227504673093257352300630156081 : Rat) / 45996020417911787267797914718837156884916923058809421872024891845559755569)
def q11EdgeS001G026082E0LogP4 : Rat := ((77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641 : Rat) / 164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441)
def q11EdgeS001G026082E0LogP5 : Rat := ((7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801 : Rat) / 590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449)
def q11EdgeS001G026082E0LogP6 : Rat := ((678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561 : Rat) / 2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761)
theorem q11EdgeS001G026082E0LogH6_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 6 0 = q11EdgeS001G026082E0LogH6 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082E0LogH5_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 5 1 = q11EdgeS001G026082E0LogH5 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3582944541709105410486289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH6)) = q11EdgeS001G026082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 5 0 q11EdgeS001G026082E0LogH6 q11EdgeS001G026082E0LogH5 q11EdgeS001G026082E0LogH6_exact hBridge32
theorem q11EdgeS001G026082E0LogH4_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 4 2 = q11EdgeS001G026082E0LogH4 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH4 = N3.frac (40255976199520811237491028) (354711509629201435638142611) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39412389958800159515349179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (1 : Int) * (39412389958800159515349179 : Int) = (93731804524516858015761 : Int) * 3582944541709105410486289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH5) = N3.frac (93731804524516858015761) (39412389958800159515349179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39412389958800159515349179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354711509629201435638142611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39412389958800159515349179 + (93731804524516858015761 : Int) * 9) * (354711509629201435638142611 : Int) = (40255976199520811237491028 : Int) * 9 * 39412389958800159515349179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH5)) = N3.frac (40255976199520811237491028) (354711509629201435638142611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354711509629201435638142611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354711509629201435638142611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40255976199520811237491028 : Int) * 354711509629201435638142611 = (40255976199520811237491028 : Int) * 354711509629201435638142611 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH5)) = q11EdgeS001G026082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 4 1 q11EdgeS001G026082E0LogH5 q11EdgeS001G026082E0LogH4 q11EdgeS001G026082E0LogH5_exact hBridge32
theorem q11EdgeS001G026082E0LogH3_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 3 3 = q11EdgeS001G026082E0LogH3 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH3 = N3.frac (144147169372431520302935109152670036995145675867415) (988486852350156497838011599701277234469626188347117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH4 = N3.frac (40255976199520811237491028) (354711509629201435638142611) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354711509629201435638142611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141212407478593785405430228528753890638518026906731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (40255976199520811237491028 : Int) * (141212407478593785405430228528753890638518026906731 : Int) = (419251699119676413929268660559449479518235565812 : Int) * 3582944541709105410486289 * 354711509629201435638142611 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH4) = N3.frac (419251699119676413929268660559449479518235565812) (141212407478593785405430228528753890638518026906731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141212407478593785405430228528753890638518026906731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (988486852350156497838011599701277234469626188347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141212407478593785405430228528753890638518026906731 + (419251699119676413929268660559449479518235565812 : Int) * 7) * (988486852350156497838011599701277234469626188347117 : Int) = (144147169372431520302935109152670036995145675867415 : Int) * 7 * 141212407478593785405430228528753890638518026906731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH4)) = N3.frac (144147169372431520302935109152670036995145675867415) (988486852350156497838011599701277234469626188347117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (988486852350156497838011599701277234469626188347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (988486852350156497838011599701277234469626188347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144147169372431520302935109152670036995145675867415 : Int) * 988486852350156497838011599701277234469626188347117 = (144147169372431520302935109152670036995145675867415 : Int) * 988486852350156497838011599701277234469626188347117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH4)) = q11EdgeS001G026082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 3 2 q11EdgeS001G026082E0LogH4 q11EdgeS001G026082E0LogH3 q11EdgeS001G026082E0LogH4_exact hBridge32
theorem q11EdgeS001G026082E0LogH2_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 2 4 = q11EdgeS001G026082E0LogH2 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH2 = N3.frac (3609249443691103492798190686659232574170812244591549866035933829005182817888) (17708467860896038098102197166752305400693015377641627420729583360540505894065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH3 = N3.frac (144147169372431520302935109152670036995145675867415) (988486852350156497838011599701277234469626188347117) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (988486852350156497838011599701277234469626188347117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3541693572179207619620439433350461080138603075528325484145916672108101178813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (144147169372431520302935109152670036995145675867415 : Int) * (3541693572179207619620439433350461080138603075528325484145916672108101178813 : Int) = (13511174302379174635550250661754298806441833812644876378003431379416327815 : Int) * 3582944541709105410486289 * 988486852350156497838011599701277234469626188347117 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH3) = N3.frac (13511174302379174635550250661754298806441833812644876378003431379416327815) (3541693572179207619620439433350461080138603075528325484145916672108101178813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3541693572179207619620439433350461080138603075528325484145916672108101178813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17708467860896038098102197166752305400693015377641627420729583360540505894065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3541693572179207619620439433350461080138603075528325484145916672108101178813 + (13511174302379174635550250661754298806441833812644876378003431379416327815 : Int) * 5) * (17708467860896038098102197166752305400693015377641627420729583360540505894065 : Int) = (3609249443691103492798190686659232574170812244591549866035933829005182817888 : Int) * 5 * 3541693572179207619620439433350461080138603075528325484145916672108101178813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH3)) = N3.frac (3609249443691103492798190686659232574170812244591549866035933829005182817888) (17708467860896038098102197166752305400693015377641627420729583360540505894065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17708467860896038098102197166752305400693015377641627420729583360540505894065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17708467860896038098102197166752305400693015377641627420729583360540505894065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3609249443691103492798190686659232574170812244591549866035933829005182817888 : Int) * 17708467860896038098102197166752305400693015377641627420729583360540505894065 = (3609249443691103492798190686659232574170812244591549866035933829005182817888 : Int) * 17708467860896038098102197166752305400693015377641627420729583360540505894065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH3)) = q11EdgeS001G026082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 2 3 q11EdgeS001G026082E0LogH3 q11EdgeS001G026082E0LogH2 q11EdgeS001G026082E0LogH3_exact hBridge32
theorem q11EdgeS001G026082E0LogH1_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 1 5 = q11EdgeS001G026082E0LogH1 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH1 = N3.frac (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089) (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH2 = N3.frac (3609249443691103492798190686659232574170812244591549866035933829005182817888) (17708467860896038098102197166752305400693015377641627420729583360540505894065) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17708467860896038098102197166752305400693015377641627420729583360540505894065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (3609249443691103492798190686659232574170812244591549866035933829005182817888 : Int) * (63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785 : Int) = (338301463336275727130666328073916691633949505738617770542099807487779655394745820385150642296732768 : Int) * 3582944541709105410486289 * 17708467860896038098102197166752305400693015377641627420729583360540505894065 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH2) = N3.frac (338301463336275727130666328073916691633949505738617770542099807487779655394745820385150642296732768) (63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785 + (338301463336275727130666328073916691633949505738617770542099807487779655394745820385150642296732768 : Int) * 3) * (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 : Int) = (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089 : Int) * 3 * 63448458264228577443707230989258491549096608311776569215955447739074703467322937665597260462368974785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH2)) = N3.frac (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089) (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089 : Int) * 190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 = (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089 : Int) * 190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH2)) = q11EdgeS001G026082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 1 4 q11EdgeS001G026082E0LogH2 q11EdgeS001G026082E0LogH1 q11EdgeS001G026082E0LogH2_exact hBridge32
theorem q11EdgeS001G026082E0LogH0_exact : hsum (q11EdgeS001G026082E0LogY ^ 2) 0 6 = q11EdgeS001G026082E0LogH0 := by
  have hBridge1 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt2 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge6 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge8 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082E0LogH0 = N3.frac (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108) (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082E0LogH1 = N3.frac (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089) (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355) := rfl
  have hInt19 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93731804524516858015761 : Int) * (64463362654237404625099229973480241623998456828992422527581747161538042433507175126752712389259173089 : Int) * (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) = (2014089102433340205439881807750108994659577892370029775622688455660062020899581984427106299624334516581622157429182729685243 : Int) * 3582944541709105410486289 * 190345374792685732331121692967775474647289824935329707647866343217224110401968812996791781387106924355 := rfl
  have hBridge23 : ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH1) = N3.frac (2014089102433340205439881807750108994659577892370029775622688455660062020899581984427106299624334516581622157429182729685243) (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 + (2014089102433340205439881807750108994659577892370029775622688455660062020899581984427106299624334516581622157429182729685243 : Int) * 1) * (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) = (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108 : Int) * 1 * 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH1)) = N3.frac (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108) (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108 : Int) * 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 = (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108 : Int) * 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082E0LogY ^ 2) * q11EdgeS001G026082E0LogH1)) = q11EdgeS001G026082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 0 5 q11EdgeS001G026082E0LogH1 q11EdgeS001G026082E0LogH0 q11EdgeS001G026082E0LogH1_exact hBridge32
theorem q11EdgeS001G026082E0LogP0_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082E0LogP0 := by
  have hBridge1 : q11EdgeS001G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082E0LogP1_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082E0LogP1 := by
  have hBridge1 : q11EdgeS001G026082E0LogP1 = N3.frac (93731804524516858015761) (3582944541709105410486289) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93731804524516858015761 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP0 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93731804524516858015761 : Int) * 3582944541709105410486289 = (93731804524516858015761 : Int) * 3582944541709105410486289 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP0 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 0 q11EdgeS001G026082E0LogP0 q11EdgeS001G026082E0LogP1 q11EdgeS001G026082E0LogP0_exact hBridge19
theorem q11EdgeS001G026082E0LogP2_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082E0LogP2 := by
  have hBridge1 : q11EdgeS001G026082E0LogP2 = N3.frac (8785651179422238935576212268413984398124409121) (12837491588963071400493657138977626421683456991521) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP1 = N3.frac (93731804524516858015761) (3582944541709105410486289) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12837491588963071400493657138977626421683456991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93731804524516858015761 : Int) * (93731804524516858015761 : Int) * (12837491588963071400493657138977626421683456991521 : Int) = (8785651179422238935576212268413984398124409121 : Int) * 3582944541709105410486289 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP1 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (8785651179422238935576212268413984398124409121) (12837491588963071400493657138977626421683456991521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12837491588963071400493657138977626421683456991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12837491588963071400493657138977626421683456991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8785651179422238935576212268413984398124409121 : Int) * 12837491588963071400493657138977626421683456991521 = (8785651179422238935576212268413984398124409121 : Int) * 12837491588963071400493657138977626421683456991521 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP1 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 1 q11EdgeS001G026082E0LogP1 q11EdgeS001G026082E0LogP2 q11EdgeS001G026082E0LogP1_exact hBridge19
theorem q11EdgeS001G026082E0LogP3_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082E0LogP3 := by
  have hBridge1 : q11EdgeS001G026082E0LogP3 = N3.frac (823494938970196285403615825457948162897227504673093257352300630156081) (45996020417911787267797914718837156884916923058809421872024891845559755569) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP2 = N3.frac (8785651179422238935576212268413984398124409121) (12837491588963071400493657138977626421683456991521) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (12837491588963071400493657138977626421683456991521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45996020417911787267797914718837156884916923058809421872024891845559755569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8785651179422238935576212268413984398124409121 : Int) * (93731804524516858015761 : Int) * (45996020417911787267797914718837156884916923058809421872024891845559755569 : Int) = (823494938970196285403615825457948162897227504673093257352300630156081 : Int) * 12837491588963071400493657138977626421683456991521 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP2 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (823494938970196285403615825457948162897227504673093257352300630156081) (45996020417911787267797914718837156884916923058809421872024891845559755569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45996020417911787267797914718837156884916923058809421872024891845559755569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45996020417911787267797914718837156884916923058809421872024891845559755569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (823494938970196285403615825457948162897227504673093257352300630156081 : Int) * 45996020417911787267797914718837156884916923058809421872024891845559755569 = (823494938970196285403615825457948162897227504673093257352300630156081 : Int) * 45996020417911787267797914718837156884916923058809421872024891845559755569 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP2 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 2 q11EdgeS001G026082E0LogP2 q11EdgeS001G026082E0LogP3 q11EdgeS001G026082E0LogP2_exact hBridge19
theorem q11EdgeS001G026082E0LogP4_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082E0LogP4 := by
  have hBridge1 : q11EdgeS001G026082E0LogP4 = N3.frac (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641) (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP3 = N3.frac (823494938970196285403615825457948162897227504673093257352300630156081) (45996020417911787267797914718837156884916923058809421872024891845559755569) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (45996020417911787267797914718837156884916923058809421872024891845559755569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (823494938970196285403615825457948162897227504673093257352300630156081 : Int) * (93731804524516858015761 : Int) * (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 : Int) = (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641 : Int) * 45996020417911787267797914718837156884916923058809421872024891845559755569 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP3 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641) (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641 : Int) * 164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 = (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641 : Int) * 164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP3 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 3 q11EdgeS001G026082E0LogP3 q11EdgeS001G026082E0LogP4 q11EdgeS001G026082E0LogP3_exact hBridge19
theorem q11EdgeS001G026082E0LogP5_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082E0LogP5 := by
  have hBridge1 : q11EdgeS001G026082E0LogP5 = N3.frac (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801) (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP4 = N3.frac (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641) (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77187666646483378045507994439407705709368771166196129929601796803433022130141265945387992641 : Int) * (93731804524516858015761 : Int) * (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 : Int) = (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801 : Int) * 164801190296697603749888911660411666361289891718900179781702461659934294720319318611940936265893441 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP4 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801) (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801 : Int) * 590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 = (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801 : Int) * 590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP4 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 4 q11EdgeS001G026082E0LogP4 q11EdgeS001G026082E0LogP5 q11EdgeS001G026082E0LogP4_exact hBridge19
theorem q11EdgeS001G026082E0LogP6_exact : (q11EdgeS001G026082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082E0LogP6 := by
  have hBridge1 : q11EdgeS001G026082E0LogP6 = N3.frac (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561) (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761) := rfl
  have hBridge2 : q11EdgeS001G026082E0LogP5 = N3.frac (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801) (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449) := rfl
  have hBridge3 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hInt4 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge8 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge10 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge9.trans hBridge8
  have hInt11 : (590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7234939281811749667200871430898911726255087302697020941219520500812123411741649932470053801790120347549702130014801 : Int) * (93731804524516858015761 : Int) * (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 : Int) = (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561 : Int) * 590473525240716265377414387371376520989236675659050111292121023577993463786094521406354129008802198553747964452420865530449 * 3582944541709105410486289 := rfl
  have hBridge15 : (q11EdgeS001G026082E0LogP5 * (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561) (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561 : Int) * 2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 = (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561 : Int) * 2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 := rfl
  have hBridge19 : (q11EdgeS001G026082E0LogP5 * (q11EdgeS001G026082E0LogY ^ 2)) = q11EdgeS001G026082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0LogY ^ 2) 5 q11EdgeS001G026082E0LogP5 q11EdgeS001G026082E0LogP6 q11EdgeS001G026082E0LogP5_exact hBridge19
def q11EdgeS001G026082E0LogPositive : QI := ⟨((481886012677 : Rat) / 274877906944), ((7529468949 : Rat) / 4294967296)⟩
theorem q11EdgeS001G026082E0LogPositive_exact : logPos q11EdgeS001G026082E0LogArgument q11EdgeS001G026082E0LogK = q11EdgeS001G026082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082E0LogArgument q11EdgeS001G026082E0LogK q11EdgeS001G026082E0LogDown q11EdgeS001G026082E0LogUp q11EdgeS001G026082E0LogY q11EdgeS001G026082E0LogH0 q11EdgeS001G026082E0LogP6 q11EdgeS001G026082E0LogPositive
    q11EdgeS001G026082E0LogDown_exact q11EdgeS001G026082E0LogUp_exact q11EdgeS001G026082E0LogY_exact q11EdgeS001G026082E0LogH0_exact q11EdgeS001G026082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0LogDown = N3.frac (793355124457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082E0LogUp = N3.frac (396677562229) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082E0LogY = N3.frac (-306156503319) (1892866752233) := rfl
  have hBridge7 : q11EdgeS001G026082E0LogH0 = N3.frac (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108) (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865) := rfl
  have hBridge8 : q11EdgeS001G026082E0LogP6 = N3.frac (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561) (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793355124457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793355124456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892866752233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892866752232 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306156503319 : Int) * 1 < (0 : Int) * 1892866752233 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306156503318 rfl
  have hBridge16 : q11EdgeS001G026082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082E0LogY) = N3.frac (306156503319) (1892866752233) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306156503319) (1892866752233))
  have hInt18 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306156503319 : Int) * (229346396320109102375744420945730069575515698021104322623089282533187545578545972725873445968013180959774588471611215958908108 : Int) * (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) = (-70215890746178171787941707596367141164874472722334827281201080713905161525567573874042957137679994604346976400900698376001075934518010452 : Int) * 1892866752233 * 227332307217675762170304539137979960580856120128734292847466594077527483557646390741446339668388846443192966314182033229222865 := rfl
  have hBridge22 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0) = N3.frac (-70215890746178171787941707596367141164874472722334827281201080713905161525567573874042957137679994604346976400900698376001075934518010452) (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70215890746178171787941707596367141164874472722334827281201080713905161525567573874042957137679994604346976400900698376001075934518010452 : Int) * (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) = (-140431781492356343575883415192734282329748945444669654562402161427810323051135147748085914275359989208693952801801396752002151869036020904 : Int) * 1 * 430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) = N3.frac (-140431781492356343575883415192734282329748945444669654562402161427810323051135147748085914275359989208693952801801396752002151869036020904) (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4004613058389222557479126459393664879472383480712282315600185050775860690091655651667553310809712090687328961450520757342414196716411466583724404727004551978313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306156503319 : Int) * (678143914509527304733842670533598062040457725956358084490126397582577120860301912955166726226411353344509778417581691300005769286421278561 : Int) * (4004613058389222557479126459393664879472383480712282315600185050775860690091655651667553310809712090687328961450520757342414196716411466583724404727004551978313 : Int) = (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 1892866752233 * 2115633894284958025461018420097035751404953702010466768995130140888012896570095519732981740656580218233103483980581664089020181059036195907026513761 := rfl
  have hBridge32 : ((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) = N3.frac (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959) (4004613058389222557479126459393664879472383480712282315600185050775860690091655651667553310809712090687328961450520757342414196716411466583724404727004551978313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892866752233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306156503319 : Int) * (-306156503319 : Int) * (3582944541709105410486289 : Int) = (93731804524516858015761 : Int) * 1892866752233 * 1892866752233 := rfl
  have hBridge37 : (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) = N3.frac (93731804524516858015761) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082E0LogY ^ 2) = (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogY) := pow_two q11EdgeS001G026082E0LogY
  have hBridge39 : (q11EdgeS001G026082E0LogY ^ 2) = N3.frac (93731804524516858015761) (3582944541709105410486289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3582944541709105410486289 - (93731804524516858015761 : Int) * 1) * (3582944541709105410486289 : Int) = (3489212737184588552470528 : Int) * 1 * 3582944541709105410486289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2)) = N3.frac (3489212737184588552470528) (3582944541709105410486289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4004613058389222557479126459393664879472383480712282315600185050775860690091655651667553310809712090687328961450520757342414196716411466583724404727004551978313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3582944541709105410486289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3899850172998254320726749694621717616452080564270156716100595267331385229848573636878583465013596965451995177004914751793810398142401935166215193994421942091776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3489212737184588552470528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 3582944541709105410486289 * (3899850172998254320726749694621717616452080564270156716100595267331385229848573636878583465013596965451995177004914751793810398142401935166215193994421942091776 : Int) = (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 4004613058389222557479126459393664879472383480712282315600185050775860690091655651667553310809712090687328961450520757342414196716411466583724404727004551978313 * (3489212737184588552470528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))) = N3.frac (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959) (3899850172998254320726749694621717616452080564270156716100595267331385229848573636878583465013596965451995177004914751793810398142401935166215193994421942091776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3899850172998254320726749694621717616452080564270156716100595267331385229848573636878583465013596965451995177004914751793810398142401935166215193994421942091776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * (1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 : Int) = (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 1 * 3899850172998254320726749694621717616452080564270156716100595267331385229848573636878583465013596965451995177004914751793810398142401935166215193994421942091776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2)))) = N3.frac (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959) (1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G026082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G026082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396677562229 : Int) * 1099511627776 - (793355124457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793355124457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793355124457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793355124457 : Int) = (1 : Int) * 1099511627776 * (793355124457 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) / q11EdgeS001G026082E0LogDown) = N3.frac (1) (793355124457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140431781492356343575883415192734282329748945444669654562402161427810323051135147748085914275359989208693952801801396752002151869036020904 : Int) * 1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 - (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545) * (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) = (-34999740060608479429749271892535590190137022774706568446878064529345135214080172802355672058595455878562670523644222767295277385567585161919911536379821234697553 : Int) * 430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 * 1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) = N3.frac (-34999740060608479429749271892535590190137022774706568446878064529345135214080172802355672058595455878562670523644222767295277385567585161919911536379821234697553) (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34999740060608479429749271892535590190137022774706568446878064529345135214080172802355672058595455878562670523644222767295277385567585161919911536379821234697553 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) * (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Int) = (17930202243903904251938495850138216391527393775580404338852149312222014866318046366540385262334159532453070629998123325799322775154632539968826986169882343216816290434443416959 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogK : Rat) * L2.lo)) = N3.frac (17930202243903904251938495850138216391527393775580404338852149312222014866318046366540385262334159532453070629998123325799322775154632539968826986169882343216816290434443416959) (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140431781492356343575883415192734282329748945444669654562402161427810323051135147748085914275359989208693952801801396752002151869036020904 : Int) * 1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 + (207618169613295748528867827972843338582101363689036936343353864864219785879240486749000550916134671845677689726530303640443849729257384431393020043959 : Int) * 430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545) * (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) = (-34999740037770480772286739554360129113124255530675418441084001531576210079015996355639218516205395277787856620619676897376943985118761691701599248926589029862063 : Int) * 430309766040756504510147276434645965444922488302738578763196013593491600412559432076216013793148949982688023877635117926559569699093407545 * 1949925086499127160363374847310858808226040282135078358050297633665692614924286818439291732506798482725997588502457375896905199071200967583107596997210971045888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) = N3.frac (-34999740037770480772286739554360129113124255530675418441084001531576210079015996355639218516205395277787856620619676897376943985118761691701599248926589029862063) (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793355124457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34999740037770480772286739554360129113124255530675418441084001531576210079015996355639218516205395277787856620619676897376943985118761691701599248926589029862063 : Int) * 793355124457 + (1 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) * (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) = (-34999740037635300603341773294065154279575069636061527648744603698943491669374186592002362352114977455896341400576165321333035601132243625843519157771939455584943 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 * 793355124457 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) / q11EdgeS001G026082E0LogDown)) = N3.frac (-34999740037635300603341773294065154279575069636061527648744603698943491669374186592002362352114977455896341400576165321333035601132243625843519157771939455584943) (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34999740037635300603341773294065154279575069636061527648744603698943491669374186592002362352114977455896341400576165321333035601132243625843519157771939455584943 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840) * (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Int) = (17930202246094797313264449928597268657841128782718783674397761406810669524996509856064096370345690003082649435819702228579095665869110746898928546424420873448656686696091576961 : Int) * 107245879757451993819985616602097234452432215517429309692766369851613093820835775014161045287873916549929867367635155674329785948916053217070917834846603407523840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) / q11EdgeS001G026082E0LogDown)) + ((q11EdgeS001G026082E0LogK : Rat) * L2.hi)) = N3.frac (17930202246094797313264449928597268657841128782718783674397761406810669524996509856064096370345690003082649435819702228579095665869110746898928546424420873448656686696091576961) (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927544050708 : Int) * 10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 ≤ (17930202243903904251938495850138216391527393775580404338852149312222014866318046366540385262334159532453070629998123325799322775154632539968826986169882343216816290434443416959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4331074462717515727208671750626358078360175252749524654195697469317496702170577533494597503018136991422974558289104410068046103114732221301510499566206119928859597157573853184 rfl
  have hInt115 : (17930202243903904251938495850138216391527393775580404338852149312222014866318046366540385262334159532453070629998123325799322775154632539968826986169882343216816290434443416959 : Int) * 1099511627776 < ((1927544050708 : Int)+1) * 10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5896689643789975748848916502594890019291517663875432401159982028555150947674142831472848374807973519396447912531814214269129833480808132194174871341253464071140402842426146815 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogK : Rat) * L2.lo))) = N3.frac (1927544050708) 1099511627776 := root129_rdn_cert (1927544050708 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927544050944 : Int)-1) * 10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 < (17930202246094797313264449928597268657841128782718783674397761406810669524996509856064096370345690003082649435819702228579095665869110746898928546424420873448656686696091576961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9718905575100580576414007340509683935246782754201867861055580374728375349462015084275238552833719271013138337181370007904589955356479518280452603234624637806493201551889268735 rfl
  have hInt119 : (17930202246094797313264449928597268657841128782718783674397761406810669524996509856064096370345690003082649435819702228579095665869110746898928546424420873448656686696091576961 : Int) * 1099511627776 ≤ (1927544050944 : Int) * 10227764106507491476057588253221248097651692916624957055355679497872647649844720364967445877826110510819422470820918624337175936595540353495685370907459584000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 508858531406910899643580912711564162404910162423089194300099123144272300382705280692207324992391239806284133639548616432585981239060835215232767672834946193506798448110731264 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) / q11EdgeS001G026082E0LogDown)) + ((q11EdgeS001G026082E0LogK : Rat) * L2.hi))) = N3.frac (1927544050944) 1099511627776 := root129_rup_cert (1927544050944 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082E0LogPositive.lo = N3.frac (481886012677) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G026082E0LogPositive.hi = N3.frac (7529468949) (4294967296) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927544050708 : Int) * 274877906944 = (481886012677 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogK : Rat) * L2.lo))) = q11EdgeS001G026082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927544050944 : Int) * 4294967296 = (7529468949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082E0LogY * q11EdgeS001G026082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082E0LogY) * q11EdgeS001G026082E0LogP6) / ((1 : Rat) - (q11EdgeS001G026082E0LogY ^ 2))))) + ((q11EdgeS001G026082E0LogUp - q11EdgeS001G026082E0LogDown) / q11EdgeS001G026082E0LogDown)) + ((q11EdgeS001G026082E0LogK : Rat) * L2.hi))) = q11EdgeS001G026082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082E0LogValue : QI := ⟨((481886012677 : Rat) / 274877906944), ((7529468949 : Rat) / 4294967296)⟩
theorem q11EdgeS001G026082E0LogValue_exact : logI q11EdgeS001G026082E0LogArgument = q11EdgeS001G026082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082E0LogArgument q11EdgeS001G026082E0LogK q11EdgeS001G026082E0LogPositive q11EdgeS001G026082E0LogValue q11EdgeS001G026082E0LogK_exact q11EdgeS001G026082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0LogArgument = N3.frac (145063586772854376841558206334368663899067361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (145063586772854376841558206334368663899067361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145063586772854376841558206334368663899067360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082E0LogPositive.lo = N3.frac (481886012677) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G026082E0LogPositive.hi = N3.frac (7529468949) (4294967296) := rfl
  have hBridge11 : q11EdgeS001G026082E0LogValue.lo = N3.frac (481886012677) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G026082E0LogValue.hi = N3.frac (7529468949) (4294967296) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481886012677 : Int) * 274877906944 = (481886012677 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G026082E0LogPositive.lo = q11EdgeS001G026082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (7529468949 : Int) * 4294967296 = (7529468949 : Int) * 4294967296 := rfl
  have hBridge20 : q11EdgeS001G026082E0LogPositive.hi = q11EdgeS001G026082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082E0AtanMagnitude : Rat := ((12030042883194277978481 : Rat) / 584512618650000000000)
def q11EdgeS001G026082E0AtanReduced : Rat := ((584512618650000000000 : Rat) / 12030042883194277978481)
def q11EdgeS001G026082E0AtanRatio : Rat := ((584512618650000000000 : Rat) / 12030042883194277978481)
def q11EdgeS001G026082E0AtanDown : Rat := ((26711393593 : Rat) / 549755813888)
def q11EdgeS001G026082E0AtanUp : Rat := ((53422787187 : Rat) / 1099511627776)
def q11EdgeS001G026082E0AtanIndex : Nat := 0
theorem q11EdgeS001G026082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082E0AtanArgument = q11EdgeS001G026082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082E0AtanArgument = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (12030042883194277978481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030042883194277978481 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082E0AtanMagnitude = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030042883194277978481 : Int) * 584512618650000000000 = (12030042883194277978481 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082E0AtanArgument = q11EdgeS001G026082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082E0AtanMagnitude = q11EdgeS001G026082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G026082E0AtanMagnitude = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (12030042883194277978481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11445530264544277978480 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (12030042883194277978481 : Int) = (584512618650000000000 : Int) * 1 * (12030042883194277978481 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082E0AtanMagnitude) = N3.frac (584512618650000000000) (12030042883194277978481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082E0AtanReduced = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hInt14 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 12030042883194277978481 = (584512618650000000000 : Int) * 12030042883194277978481 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082E0AtanMagnitude) = q11EdgeS001G026082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082E0AtanIndex_exact : atIdx q11EdgeS001G026082E0AtanReduced = q11EdgeS001G026082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G026082E0AtanReduced = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12030042883194277978481 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12030042883194277978480 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 12030042883194277978481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7353941933994277978480 rfl
  have hBridge13 : q11EdgeS001G026082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082E0AtanIndex]
theorem q11EdgeS001G026082E0AtanRatio_exact : (q11EdgeS001G026082E0AtanReduced - (q11EdgeS001G026082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082E0AtanReduced * ((q11EdgeS001G026082E0AtanIndex : Rat) / 4)) = q11EdgeS001G026082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G026082E0AtanReduced = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 12030042883194277978481) * (12030042883194277978481 : Int) = (584512618650000000000 : Int) * 12030042883194277978481 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082E0AtanReduced - ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (12030042883194277978481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12030042883194277978481 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082E0AtanReduced * ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082E0AtanReduced * ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (12030042883194277978481 : Int) = (584512618650000000000 : Int) * 12030042883194277978481 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082E0AtanReduced - ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082E0AtanReduced * ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (12030042883194277978481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082E0AtanRatio = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hInt35 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12030042883194277978481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 12030042883194277978481 = (584512618650000000000 : Int) * 12030042883194277978481 := rfl
  have hBridge38 : ((q11EdgeS001G026082E0AtanReduced - ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082E0AtanReduced * ((q11EdgeS001G026082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082E0AtanDown_exact : rdn q11EdgeS001G026082E0AtanRatio = q11EdgeS001G026082E0AtanDown := by
  have hBridge1 : q11EdgeS001G026082E0AtanRatio = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hInt2 : 0 < (12030042883194277978481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53422787186 : Int) * 12030042883194277978481 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132067285083249455534 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((53422787186 : Int)+1) * 12030042883194277978481 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11897975598111028522946 rfl
  have hBridge5 : (rdn q11EdgeS001G026082E0AtanRatio) = N3.frac (53422787186) 1099511627776 := root129_rdn_cert (53422787186 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53422787186 : Int) * 549755813888 = (26711393593 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082E0AtanRatio) = q11EdgeS001G026082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082E0AtanUp_exact : rup q11EdgeS001G026082E0AtanRatio = q11EdgeS001G026082E0AtanUp := by
  have hBridge1 : q11EdgeS001G026082E0AtanRatio = N3.frac (584512618650000000000) (12030042883194277978481) := rfl
  have hInt2 : 0 < (12030042883194277978481 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53422787187 : Int)-1) * 12030042883194277978481 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132067285083249455533 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (53422787187 : Int) * 12030042883194277978481 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11897975598111028522947 rfl
  have hBridge5 : (rup q11EdgeS001G026082E0AtanRatio) = N3.frac (53422787187) 1099511627776 := root129_rup_cert (53422787187 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082E0AtanUp = N3.frac (53422787187) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53422787187 : Int) * 1099511627776 = (53422787187 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082E0AtanRatio) = q11EdgeS001G026082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082E0AtanH0 : Rat := ((8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G026082E0AtanH1 : Rat := ((9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G026082E0AtanH2 : Rat := ((19099439010543358851560666457740577169109177589225736944187846820963554837 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G026082E0AtanH3 : Rat := ((9026469041817596263445344089657811277586281026015 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G026082E0AtanH4 : Rat := ((3318124517011108777395143 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G026082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082E0AtanP1 : Rat := ((713498547680161449649 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G026082E0AtanP2 : Rat := ((509080177541699621562569917594629162223201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G026082E0AtanP3 : Rat := ((363227967328761423439676213538989895959162645303249779861106449 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G026082E0AtanP4 : Rat := ((259162627165888407745250700448929919918406366979292844442597284654899891224942686401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G026082E0AtanP5 : Rat := ((184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G026082E0AtanP6 : Rat := ((131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G026082E0AtanH6_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 6 0 = q11EdgeS001G026082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082E0AtanH5_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 5 1 = q11EdgeS001G026082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-713498547680161449649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH6)) = q11EdgeS001G026082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 5 0 q11EdgeS001G026082E0AtanH6 q11EdgeS001G026082E0AtanH5 q11EdgeS001G026082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b0afdefbb0a703b : q11EdgeS001G026082E0AtanH4 = N3.frac (3318124517011108777395143) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanH4_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 4 2 = q11EdgeS001G026082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH4 = N3.frac (3318124517011108777395143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b0afdefbb0a703b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-713498547680161449649 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-713498547680161449649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH5) = N3.frac (-713498547680161449649) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-713498547680161449649 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3318124517011108777395143 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH5)) = N3.frac (3318124517011108777395143) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3318124517011108777395143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3318124517011108777395143 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH5)) = q11EdgeS001G026082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 4 1 q11EdgeS001G026082E0AtanH5 q11EdgeS001G026082E0AtanH4 q11EdgeS001G026082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5423476cd624b28c : q11EdgeS001G026082E0AtanH3 = N3.frac (9026469041817596263445344089657811277586281026015) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanH3_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 3 3 = q11EdgeS001G026082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH3 = N3.frac (9026469041817596263445344089657811277586281026015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5423476cd624b28c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH4 = N3.frac (3318124517011108777395143) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0b0afdefbb0a703b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-713498547680161449649 : Int) * (3318124517011108777395143 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-2367477023909363277136544682027129504971654807 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH4) = N3.frac (-2367477023909363277136544682027129504971654807) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-2367477023909363277136544682027129504971654807 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9026469041817596263445344089657811277586281026015 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH4)) = N3.frac (9026469041817596263445344089657811277586281026015) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9026469041817596263445344089657811277586281026015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9026469041817596263445344089657811277586281026015 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH4)) = q11EdgeS001G026082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 3 2 q11EdgeS001G026082E0AtanH4 q11EdgeS001G026082E0AtanH3 q11EdgeS001G026082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_914a61d9b491be37 : q11EdgeS001G026082E0AtanH2 = N3.frac (19099439010543358851560666457740577169109177589225736944187846820963554837) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanH2_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 2 4 = q11EdgeS001G026082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH2 = N3.frac (19099439010543358851560666457740577169109177589225736944187846820963554837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_914a61d9b491be37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH3 = N3.frac (9026469041817596263445344089657811277586281026015) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5423476cd624b28c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-713498547680161449649 : Int) * (9026469041817596263445344089657811277586281026015 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-6440372552016793441695358498267477017059296326114917344534065481618735 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH3) = N3.frac (-6440372552016793441695358498267477017059296326114917344534065481618735) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-6440372552016793441695358498267477017059296326114917344534065481618735 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19099439010543358851560666457740577169109177589225736944187846820963554837 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH3)) = N3.frac (19099439010543358851560666457740577169109177589225736944187846820963554837) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19099439010543358851560666457740577169109177589225736944187846820963554837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19099439010543358851560666457740577169109177589225736944187846820963554837 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH3)) = q11EdgeS001G026082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 2 3 q11EdgeS001G026082E0AtanH3 q11EdgeS001G026082E0AtanH2 q11EdgeS001G026082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_631993b67564e3d7 : q11EdgeS001G026082E0AtanH1 = N3.frac (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanH1_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 1 5 = q11EdgeS001G026082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH1 = N3.frac (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_631993b67564e3d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH2 = N3.frac (19099439010543358851560666457740577169109177589225736944187846820963554837) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_914a61d9b491be37
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-713498547680161449649 : Int) * (19099439010543358851560666457740577169109177589225736944187846820963554837 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-13627421995528506345981957351596657417066172258788777015720209085275206814868849459930225902213 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH2) = N3.frac (-13627421995528506345981957351596657417066172258788777015720209085275206814868849459930225902213) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-13627421995528506345981957351596657417066172258788777015720209085275206814868849459930225902213 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH2)) = N3.frac (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH2)) = q11EdgeS001G026082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 1 4 q11EdgeS001G026082E0AtanH2 q11EdgeS001G026082E0AtanH1 q11EdgeS001G026082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce30dab22300e685 : q11EdgeS001G026082E0AtanH0 = N3.frac (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanH0_exact : hsum (-q11EdgeS001G026082E0AtanDown ^ 2) 0 6 = q11EdgeS001G026082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge8 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (-713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082E0AtanH0 = N3.frac (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce30dab22300e685
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082E0AtanH1 = N3.frac (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_631993b67564e3d7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-713498547680161449649 : Int) * (9623345337725765029459682381030562297138104621967515712393783919956380196609505507088980752268667 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-6866242922291986148363397405201653321081871136702863465626287336249782600594453841069002866929350852623764092240847883 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH1) = N3.frac (-6866242922291986148363397405201653321081871136702863465626287336249782600594453841069002866929350852623764092240847883) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-6866242922291986148363397405201653321081871136702863465626287336249782600594453841069002866929350852623764092240847883 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH1)) = N3.frac (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082E0AtanDown ^ 2)) * q11EdgeS001G026082E0AtanH1)) = q11EdgeS001G026082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082E0AtanDown ^ 2) 0 5 q11EdgeS001G026082E0AtanH1 q11EdgeS001G026082E0AtanH0 q11EdgeS001G026082E0AtanH1_exact hBridge33
theorem q11EdgeS001G026082E0AtanP0_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7605abfde8a565d0 : q11EdgeS001G026082E0AtanP1 = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP1_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP1 = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7605abfde8a565d0
  have hBridge2 : q11EdgeS001G026082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP0 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (713498547680161449649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (713498547680161449649 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP0 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 0 q11EdgeS001G026082E0AtanP0 q11EdgeS001G026082E0AtanP1 q11EdgeS001G026082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2df2f89b5bc10e7e : q11EdgeS001G026082E0AtanP2 = N3.frac (509080177541699621562569917594629162223201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP2_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP2 = N3.frac (509080177541699621562569917594629162223201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2df2f89b5bc10e7e
  have hBridge2 : q11EdgeS001G026082E0AtanP1 = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_7605abfde8a565d0
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (713498547680161449649 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (509080177541699621562569917594629162223201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP1 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (509080177541699621562569917594629162223201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (509080177541699621562569917594629162223201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (509080177541699621562569917594629162223201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP1 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 1 q11EdgeS001G026082E0AtanP1 q11EdgeS001G026082E0AtanP2 q11EdgeS001G026082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_bf51e3a2a68b0ea3 : q11EdgeS001G026082E0AtanP3 = N3.frac (363227967328761423439676213538989895959162645303249779861106449) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP3_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP3 = N3.frac (363227967328761423439676213538989895959162645303249779861106449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf51e3a2a68b0ea3
  have hBridge2 : q11EdgeS001G026082E0AtanP2 = N3.frac (509080177541699621562569917594629162223201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_2df2f89b5bc10e7e
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (509080177541699621562569917594629162223201 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (363227967328761423439676213538989895959162645303249779861106449 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP2 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (363227967328761423439676213538989895959162645303249779861106449) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (363227967328761423439676213538989895959162645303249779861106449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (363227967328761423439676213538989895959162645303249779861106449 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP2 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 2 q11EdgeS001G026082E0AtanP2 q11EdgeS001G026082E0AtanP3 q11EdgeS001G026082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_263912d516cc51e2 : q11EdgeS001G026082E0AtanP4 = N3.frac (259162627165888407745250700448929919918406366979292844442597284654899891224942686401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP4_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP4 = N3.frac (259162627165888407745250700448929919918406366979292844442597284654899891224942686401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_263912d516cc51e2
  have hBridge2 : q11EdgeS001G026082E0AtanP3 = N3.frac (363227967328761423439676213538989895959162645303249779861106449) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bf51e3a2a68b0ea3
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (363227967328761423439676213538989895959162645303249779861106449 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (259162627165888407745250700448929919918406366979292844442597284654899891224942686401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP3 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (259162627165888407745250700448929919918406366979292844442597284654899891224942686401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (259162627165888407745250700448929919918406366979292844442597284654899891224942686401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (259162627165888407745250700448929919918406366979292844442597284654899891224942686401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP3 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 3 q11EdgeS001G026082E0AtanP3 q11EdgeS001G026082E0AtanP4 q11EdgeS001G026082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fb2766cb9d1228e4 : q11EdgeS001G026082E0AtanP5 = N3.frac (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP5_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP5 = N3.frac (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2766cb9d1228e4
  have hBridge2 : q11EdgeS001G026082E0AtanP4 = N3.frac (259162627165888407745250700448929919918406366979292844442597284654899891224942686401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_263912d516cc51e2
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (259162627165888407745250700448929919918406366979292844442597284654899891224942686401 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP4 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP4 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 4 q11EdgeS001G026082E0AtanP4 q11EdgeS001G026082E0AtanP5 q11EdgeS001G026082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_093192eb6844e7d7 : q11EdgeS001G026082E0AtanP6 = N3.frac (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanP6_exact : (q11EdgeS001G026082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G026082E0AtanP6 = N3.frac (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_093192eb6844e7d7
  have hBridge2 : q11EdgeS001G026082E0AtanP5 = N3.frac (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fb2766cb9d1228e4
  have hBridge3 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26711393593 : Int) * (26711393593 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (713498547680161449649 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082E0AtanDown ^ 2) = (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanDown) := pow_two q11EdgeS001G026082E0AtanDown
  have hBridge10 : (q11EdgeS001G026082E0AtanDown ^ 2) = N3.frac (713498547680161449649) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (184912158095836535078373888736017861478886130817786977959797493748386091317042469611919591276444558523249 : Int) * (713498547680161449649 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082E0AtanP5 * (q11EdgeS001G026082E0AtanDown ^ 2)) = N3.frac (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082E0AtanP5 * (q11EdgeS001G026082E0AtanDown ^ 2)) = q11EdgeS001G026082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082E0AtanDown ^ 2) 5 q11EdgeS001G026082E0AtanP5 q11EdgeS001G026082E0AtanP6 q11EdgeS001G026082E0AtanP5_exact hBridge19
def q11EdgeS001G026082E0AtanSeries : QI := ⟨((916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Rat) / (45045 * 2 ^ 507)), ((916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G026082E0AtanShifted : QI := ⟨((916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Rat) / (45045 * 2 ^ 507)), ((916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G026082E0AtanPositive : QI := ⟨((547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G026082E0AtanValue : QI := ⟨((836864009579 : Rat) / 549755813888), ((209216002395 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_1c769054e4fdced9 : q11EdgeS001G026082E0AtanSeries.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0ad24408a34e75b9 : q11EdgeS001G026082E0AtanSeries.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanSeries_exact : atser q11EdgeS001G026082E0AtanRatio = q11EdgeS001G026082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082E0AtanRatio q11EdgeS001G026082E0AtanDown q11EdgeS001G026082E0AtanUp q11EdgeS001G026082E0AtanH0 q11EdgeS001G026082E0AtanP6 q11EdgeS001G026082E0AtanSeries
    q11EdgeS001G026082E0AtanDown_exact q11EdgeS001G026082E0AtanUp_exact q11EdgeS001G026082E0AtanH0_exact q11EdgeS001G026082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0AtanDown = N3.frac (26711393593) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082E0AtanUp = N3.frac (53422787187) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082E0AtanH0 = N3.frac (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ce30dab22300e685
  have hBridge7 : q11EdgeS001G026082E0AtanP6 = N3.frac (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_093192eb6844e7d7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (26711393593 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26711393593 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26711393593 : Int) * (8730922651190147723966636535202646144093401109481714589618587257989281477446626971346158681816349541652654059038198668277 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (233215111365979085738685947692171681169982629189388962639792555996766331319341405681876777598630564749549190264038383650075390149261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) = N3.frac (233215111365979085738685947692171681169982629189388962639792555996766331319341405681876777598630564749549190264038383650075390149261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26711393593 : Int) * (131934556249783776036123549906132434723551866459978996272663181006925735540098417129744780047119327484604732450953858509389601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) = N3.frac (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat)) = N3.frac (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((233215111365979085738685947692171681169982629189388962639792555996766331319341405681876777598630564749549190264038383650075390149261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) - ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat))) = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((233215111365979085738685947692171681169982629189388962639792555996766331319341405681876777598630564749549190264038383650075390149261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3524155860505772462846657527519081668284174051962274551952186174195395380932597253908906167475817442278739656527888082926337918492226393 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (916304251377558192983226594741220919651168916530208513161973110404877261940838612620427136929900456314381369878253870876074919875812002033819545102554693537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) + ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat))) = N3.frac (916304251377558192983226594741220919651168916530208513161973110404877261940838612620427136929900456314381369878253870876074919875812002033819545102554693537) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53422787187 : Int) * 549755813888 - (26711393593 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G026082E0AtanUp - q11EdgeS001G026082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((916304251377558192983226594741220919651168916530208513161973110404877261940838612620427136929900456314381369878253870876074919875812002033819545102554693537 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) + ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G026082E0AtanUp - q11EdgeS001G026082E0AtanDown)) = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082E0AtanSeries.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c769054e4fdced9
  have hBridge52 : q11EdgeS001G026082E0AtanSeries.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad24408a34e75b9
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) - ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat))) = q11EdgeS001G026082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanH0) + ((q11EdgeS001G026082E0AtanDown * q11EdgeS001G026082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G026082E0AtanUp - q11EdgeS001G026082E0AtanDown)) = q11EdgeS001G026082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a32cddb120d6145e : q11EdgeS001G026082E0AtanShifted.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0341fa23302254e6 : q11EdgeS001G026082E0AtanShifted.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanShifted_exact : atanS q11EdgeS001G026082E0AtanReduced = q11EdgeS001G026082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082E0AtanReduced q11EdgeS001G026082E0AtanRatio q11EdgeS001G026082E0AtanIndex q11EdgeS001G026082E0AtanSeries q11EdgeS001G026082E0AtanShifted
    q11EdgeS001G026082E0AtanIndex_exact q11EdgeS001G026082E0AtanRatio_exact q11EdgeS001G026082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0AtanSeries.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c769054e4fdced9
  have hBridge5 : q11EdgeS001G026082E0AtanSeries.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0ad24408a34e75b9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082E0AtanSeries.lo) = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082E0AtanSeries.hi) = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082E0AtanShifted.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a32cddb120d6145e
  have hBridge17 : q11EdgeS001G026082E0AtanShifted.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0341fa23302254e6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082E0AtanSeries.lo) = q11EdgeS001G026082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082E0AtanSeries.hi) = q11EdgeS001G026082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_35867beb8e2cb9dd : q11EdgeS001G026082E0AtanPositive.lo = N3.frac (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c97cde63862bfb39 : q11EdgeS001G026082E0AtanPositive.hi = N3.frac (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082E0AtanPositive_exact : atanP q11EdgeS001G026082E0AtanMagnitude = q11EdgeS001G026082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082E0AtanMagnitude q11EdgeS001G026082E0AtanReduced q11EdgeS001G026082E0AtanShifted q11EdgeS001G026082E0AtanPositive
    q11EdgeS001G026082E0AtanReduced_exact q11EdgeS001G026082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0AtanMagnitude = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (12030042883194277978481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11445530264544277978480 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082E0AtanShifted.lo = N3.frac (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a32cddb120d6145e
  have hBridge24 : q11EdgeS001G026082E0AtanShifted.hi = N3.frac (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0341fa23302254e6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (916304251394723618208932633567219948852344841364491423725491619375879547737509128974813897471687466618641012925238051065572449334836105313174225377410875297 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082E0AtanShifted.hi) = N3.frac (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (916304251377558168560826481436217752123832250822972551952646930306314616912188425446337147067001486725661629270838995884409100137547587354297769951425790047 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082E0AtanShifted.lo) = N3.frac (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082E0AtanPositive.lo = N3.frac (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35867beb8e2cb9dd
  have hBridge46 : q11EdgeS001G026082E0AtanPositive.hi = N3.frac (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c97cde63862bfb39
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082E0AtanShifted.hi) = q11EdgeS001G026082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082E0AtanShifted.lo) = q11EdgeS001G026082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082E0AtanValue_exact : atanI q11EdgeS001G026082E0AtanArgument = q11EdgeS001G026082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082E0AtanArgument q11EdgeS001G026082E0AtanMagnitude q11EdgeS001G026082E0AtanPositive q11EdgeS001G026082E0AtanValue
    q11EdgeS001G026082E0AtanMagnitude_exact q11EdgeS001G026082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0AtanArgument = N3.frac (12030042883194277978481) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (12030042883194277978481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030042883194277978481 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082E0AtanPositive.lo = N3.frac (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_35867beb8e2cb9dd
  have hBridge10 : q11EdgeS001G026082E0AtanPositive.hi = N3.frac (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c97cde63862bfb39
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1673728019158 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 188303821629758841244831058059200637061919124290243718829134215068783129417305523502261920812517609109325935906279641256559511736764591174185808070667345742201263275114496 rfl
  have hInt13 : (547986090870565651934747070505151559372278769692771426589410205054570587341669254042896303474124304643331629263916280932989520005295199905546543173889470161565030999319971 : Int) * 1099511627776 < ((1673728019158 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 171681236799639866115384102813844294118741620250795962426419641561808537719043512935035201523469580243363738621371587743953650668287673303566104832807854257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G026082E0AtanPositive.lo) = N3.frac (1673728019158) 1099511627776 := root129_rdn_cert (1673728019158 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1673728019160 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188304335783650053266704299434794286240108917331022855097455926403532184464159100967188387476053897339548545836794012232393683078454912868050942000711487210190240871350271 rfl
  have hInt17 : (547986090870893056905726266582267924642335471995197237636244536934883149083085739137368169555256755923940725800400886358763804963880273791158782589468218980329828161493597 : Int) * 1099511627776 ≤ (1673728019160 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 171680722645748654093510861438250644940551827210016826158097930227059482672189935470108734859933292013141128690857216768119479326597351609700970902763712789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G026082E0AtanPositive.hi) = N3.frac (1673728019160) 1099511627776 := root129_rup_cert (1673728019160 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082E0AtanValue.lo = N3.frac (836864009579) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082E0AtanValue.hi = N3.frac (209216002395) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673728019158 : Int) * 549755813888 = (836864009579 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082E0AtanPositive.lo) = q11EdgeS001G026082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673728019160 : Int) * 137438953472 = (209216002395 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082E0AtanPositive.hi) = q11EdgeS001G026082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082E0 : EV := ⟨⟨((-65293652871 : Rat) / 549755813888), ((-65293652729 : Rat) / 549755813888)⟩, ⟨((481886012677 : Rat) / 549755813888), ((7529468949 : Rat) / 8589934592)⟩, ⟨((836864009579 : Rat) / 549755813888), ((209216002395 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G026082E0AtU_exact : edge q11EdgeS001G026082E0U q11EdgeS001G026082Y = q11EdgeS001G026082E0 := by
  refine q11Edge082_exact q11EdgeS001G026082E0U q11EdgeS001G026082Y q11EdgeS001G026082E0LogArgument q11EdgeS001G026082E0AtanArgument q11EdgeS001G026082E0LogValue q11EdgeS001G026082E0AtanValue q11EdgeS001G026082E0
    q11EdgeS001G026082E0LogArgument_exact q11EdgeS001G026082E0AtanArgument_exact q11EdgeS001G026082E0LogValue_exact q11EdgeS001G026082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082E0U = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (12030042883194277978481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12030042883194277978481 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082E0LogValue.lo = N3.frac (481886012677) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G026082E0LogValue.hi = N3.frac (7529468949) (4294967296) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (481886012677 : Int) * (549755813888 : Int) = (481886012677 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) = N3.frac (481886012677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4294967296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (7529468949 : Int) * (8589934592 : Int) = (7529468949 : Int) * 2 * 4294967296 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) = N3.frac (7529468949) (8589934592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082E0AtanValue.lo = N3.frac (836864009579) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082E0AtanValue.hi = N3.frac (209216002395) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((481886012677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-67869801211 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) - (1 : Rat)) = N3.frac (-67869801211) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12030042883194277978481 : Int) * (-67869801211 : Int) * (2755942427245616462820655759360000 : Int) = (-816476619042200939092180405740491 : Int) * 5013030071942223845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) - (1 : Rat))) = N3.frac (-816476619042200939092180405740491) (2755942427245616462820655759360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (836864009579 : Int) * (4306160042571275723157274624 : Int) = (764308708895249959450546875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.lo) = N3.frac (764308708895249959450546875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755942427245616462820655759360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-816476619042200939092180405740491 : Int) * 4306160042571275723157274624 + (764308708895249959450546875 : Int) * 2755942427245616462820655759360000) * (2755942427245616462820655759360000 : Int) = (-327319045349240965043830405740491 : Int) * 2755942427245616462820655759360000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.lo)) = N3.frac (-327319045349240965043830405740491) (2755942427245616462820655759360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((7529468949 : Int) * 1 - (1 : Int) * 8589934592) * (8589934592 : Int) = (-1060465643 : Int) * 8589934592 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) - (1 : Rat)) = N3.frac (-1060465643) (8589934592) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43061600425712757231572746240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12030042883194277978481 : Int) * (-1060465643 : Int) * (43061600425712757231572746240000 : Int) = (-12757447161444193890370593828283 : Int) * 5013030071942223845000 * 8589934592 := rfl
  have hBridge67 : (q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) - (1 : Rat))) = N3.frac (-12757447161444193890370593828283) (43061600425712757231572746240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (209216002395 : Int) * (1076540010642818930789318656 : Int) = (191077177224040815104296875 : Int) * 1002606014388444769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.hi) = N3.frac (191077177224040815104296875) (1076540010642818930789318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43061600425712757231572746240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43061600425712757231572746240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-12757447161444193890370593828283 : Int) * 1076540010642818930789318656 + (191077177224040815104296875 : Int) * 43061600425712757231572746240000) * (43061600425712757231572746240000 : Int) = (-5114360072482561286198718828283 : Int) * 43061600425712757231572746240000 * 1076540010642818930789318656 := rfl
  have hBridge77 : ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.hi)) = N3.frac (-5114360072482561286198718828283) (43061600425712757231572746240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755942427245616462820655759360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-130587305742 : Int) * 2755942427245616462820655759360000 ≤ (-327319045349240965043830405740491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42612078226464758667704201641984 rfl
  have hInt80 : (-327319045349240965043830405740491 : Int) * 1099511627776 < ((-130587305742 : Int)+1) * 2755942427245616462820655759360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2713330349019151704152951557718015 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.lo))) = N3.frac (-130587305742) 1099511627776 := root129_rdn_cert (-130587305742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43061600425712757231572746240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-130587305458 : Int)-1) * 43061600425712757231572746240000 < (-5114360072482561286198718828283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18073961230467869931192966971391 rfl
  have hInt84 : (-5114360072482561286198718828283 : Int) * 1099511627776 ≤ (-130587305458 : Int) * 43061600425712757231572746240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24987639195244887300379779268608 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.hi))) = N3.frac (-130587305458) 1099511627776 := root129_rup_cert (-130587305458 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082E0.g.lo = N3.frac (-65293652871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-130587305742 : Int) * 549755813888 = (-65293652871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.lo))) = q11EdgeS001G026082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082E0.g.hi = N3.frac (-65293652729) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-130587305458 : Int) * 549755813888 = (-65293652729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082E0AtanValue.hi))) = q11EdgeS001G026082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082E0.l.lo = N3.frac (481886012677) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (481886012677 : Int) * 549755813888 = (481886012677 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.lo) = q11EdgeS001G026082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082E0.l.hi = N3.frac (7529468949) (8589934592) := rfl
  have hInt102 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (7529468949 : Int) * 8589934592 = (7529468949 : Int) * 8589934592 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082E0LogValue.hi) = q11EdgeS001G026082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082E0.a.lo = N3.frac (836864009579) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836864009579 : Int) * 549755813888 = (836864009579 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082E0AtanValue.lo = q11EdgeS001G026082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082E0.a.hi = N3.frac (209216002395) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209216002395 : Int) * 137438953472 = (209216002395 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G026082E0AtanValue.hi = q11EdgeS001G026082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082E0_exact : edge (q11EdgeS001G026082X) q11EdgeS001G026082Y = q11EdgeS001G026082E0 := by
  rw [q11EdgeS001G026082E0U_exact]
  exact q11EdgeS001G026082E0AtU_exact

end Li2Lean.P0.Q11Data
end
