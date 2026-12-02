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
def q11EdgeS001G026082F03U : Rat := ((29575648134992061435981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082F03LogArgument : Rat := ((875060617606220482200576332111668683761432361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082F03AtanArgument : Rat := ((9858549378330687145327 : Rat) / 194837539550000000000)
theorem q11EdgeS001G026082F03U_exact : q11EdgeS001G026082X + frequencyEdge 3 = q11EdgeS001G026082F03U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 2 + (7 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (29575648134992061435981 : Int) * 5013030071942223845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G026082X + frequencyEdge 3) = N3.frac (29575648134992061435981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082F03U = N3.frac (29575648134992061435981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29575648134992061435981 : Int) * 5013030071942223845000 = (29575648134992061435981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X + frequencyEdge 3) = q11EdgeS001G026082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082F03LogArgument_exact : q11EdgeS001G026082F03U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082F03LogArgument := by
  have hBridge1 : q11EdgeS001G026082F03U = N3.frac (29575648134992061435981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29575648134992061435981 : Int) * (29575648134992061435981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (874718962604859401872753832111668683761432361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082F03U * q11EdgeS001G026082F03U) = N3.frac (874718962604859401872753832111668683761432361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03U ^ 2) = (q11EdgeS001G026082F03U * q11EdgeS001G026082F03U) := pow_two q11EdgeS001G026082F03U
  have hBridge8 : (q11EdgeS001G026082F03U ^ 2) = N3.frac (874718962604859401872753832111668683761432361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((874718962604859401872753832111668683761432361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082F03U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082F03LogArgument = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 = (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082F03U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082F03AtanArgument_exact : q11EdgeS001G026082F03U / q11EdgeS001G026082Y = q11EdgeS001G026082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G026082F03U = N3.frac (29575648134992061435981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29575648134992061435981 : Int) * 1002606014388444769 * (194837539550000000000 : Int) = (9858549378330687145327 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082F03U / q11EdgeS001G026082Y) = N3.frac (9858549378330687145327) (194837539550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082F03AtanArgument = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hInt10 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9858549378330687145327 : Int) * 194837539550000000000 = (9858549378330687145327 : Int) * 194837539550000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082F03U / q11EdgeS001G026082Y) = q11EdgeS001G026082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082F03LogK : Int := 5
def q11EdgeS001G026082F03LogDown : Rat := ((299107550279 : Rat) / 274877906944)
def q11EdgeS001G026082F03LogUp : Rat := ((1196430201117 : Rat) / 1099511627776)
def q11EdgeS001G026082F03LogY : Rat := ((24229643335 : Rat) / 573985457223)
theorem q11EdgeS001G026082F03LogK_exact : logRed q11EdgeS001G026082F03LogArgument = q11EdgeS001G026082F03LogK := by
  have hBridge1 : q11EdgeS001G026082F03LogArgument = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (625224734421055944404623115915582013041241 : Int) * 875060617606220482200576332111668683761432361 + (-21770763989370702858630505004507014934787197 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082F03LogArgument.num = (875060617606220482200576332111668683761432361 : Int) ∧ q11EdgeS001G026082F03LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (625224734421055944404623115915582013041241) (-21770763989370702858630505004507014934787197) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 875060617606220482200576332111668683761432361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (875060617606220482200576332111668683761432361 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 875060617606220482200576332111668683761432361 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25130470502197057979084271764086584025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25130470502197057979084271764086584025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25130470502197057979084271764086584025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (804175056070305855330696696450770688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (875060617606220482200576332111668683761432361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082F03LogArgument / pow2z (5 : Int)) = N3.frac (875060617606220482200576332111668683761432361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (804175056070305855330696696450770688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804175056070305855330696696450770688799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (875060617606220482200576332111668683761432361 : Int) * 3 ≤ (4 : Int) * 804175056070305855330696696450770688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591518371462561974721057789468076703915702917 rfl
  have hBridge42 : (q11EdgeS001G026082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (804175056070305855330696696450770688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804175056070305855330696696450770688799999999 rfl
  have hInt45 : (2 : Int) * 804175056070305855330696696450770688800000000 ≤ (875060617606220482200576332111668683761432361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1016831740678049735940335603433464673684297083 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G026082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G026082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 875060617606220482200576332111668683761432361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G026082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G026082F03LogDown_exact : rdn (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK) = q11EdgeS001G026082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogArgument = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804175056070305855330696696450770688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875060617606220482200576332111668683761432361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK) = N3.frac (875060617606220482200576332111668683761432361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804175056070305855330696696450770688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1196430201116 : Int) * 804175056070305855330696696450770688800000000 ≤ (875060617606220482200576332111668683761432361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220755838569468222448035291954024991632859136 rfl
  have hInt18 : (875060617606220482200576332111668683761432361 : Int) * 1099511627776 < ((1196430201116 : Int)+1) * 804175056070305855330696696450770688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 583419217500837632882661404496745697167140863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK)) = N3.frac (1196430201116) 1099511627776 := root129_rdn_cert (1196430201116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F03LogDown = N3.frac (299107550279) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196430201116 : Int) * 274877906944 = (299107550279 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK)) = q11EdgeS001G026082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F03LogUp_exact : rup (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK) = q11EdgeS001G026082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G026082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogArgument = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (804175056070305855330696696450770688800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (875060617606220482200576332111668683761432361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (875060617606220482200576332111668683761432361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK) = N3.frac (875060617606220482200576332111668683761432361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (804175056070305855330696696450770688800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1196430201117 : Int)-1) * 804175056070305855330696696450770688800000000 < (875060617606220482200576332111668683761432361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220755838569468222448035291954024991632859135 rfl
  have hInt18 : (875060617606220482200576332111668683761432361 : Int) * 1099511627776 ≤ (1196430201117 : Int) * 804175056070305855330696696450770688800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 583419217500837632882661404496745697167140864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK)) = N3.frac (1196430201117) 1099511627776 := root129_rup_cert (1196430201117 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F03LogUp = N3.frac (1196430201117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1196430201117 : Int) * 1099511627776 = (1196430201117 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082F03LogArgument / pow2z q11EdgeS001G026082F03LogK)) = q11EdgeS001G026082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F03LogY_exact : logCoordinate q11EdgeS001G026082F03LogDown = q11EdgeS001G026082F03LogY := by
  have hBridge1 : q11EdgeS001G026082F03LogDown = N3.frac (299107550279) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((299107550279 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (24229643335 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082F03LogDown - (1 : Rat)) = N3.frac (24229643335) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((299107550279 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (573985457223 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082F03LogDown + (1 : Rat)) = N3.frac (573985457223) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24229643335 : Int) * 274877906944 * (573985457223 : Int) = (24229643335 : Int) * 274877906944 * (573985457223 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082F03LogDown - (1 : Rat)) / (q11EdgeS001G026082F03LogDown + (1 : Rat))) = N3.frac (24229643335) (573985457223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082F03LogDown = ((q11EdgeS001G026082F03LogDown - (1 : Rat)) / (q11EdgeS001G026082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082F03LogDown = N3.frac (24229643335) (573985457223) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt23 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24229643335 : Int) * 573985457223 = (24229643335 : Int) * 573985457223 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082F03LogDown = q11EdgeS001G026082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082F03LogH0 : Rat := ((99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916 : Rat) / 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991)
def q11EdgeS001G026082F03LogH1 : Rat := ((100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213 : Rat) / 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679)
def q11EdgeS001G026082F03LogH2 : Rat := ((919026415900869597534697474319017694702014451651303177484436621684166176 : Rat) / 4589282678326625473280293920627030218344883692880855766295472433921697755)
def q11EdgeS001G026082F03LogH3 : Rat := ((398544992631038203119447618343115295176074063517 : Rat) / 2785948132128153417404640638012076196532491202319)
def q11EdgeS001G026082F03LogH4 : Rat := ((134419853210508584477372 : Rat) / 1208017452046153330529673)
def q11EdgeS001G026082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F03LogP1 : Rat := ((587075616141309922225 : Rat) / 329459305103496362871729)
def q11EdgeS001G026082F03LogP2 : Rat := ((344657779067698675294276425319235548950625 : Rat) / 108543433719278704574206778104366605059707449441)
def q11EdgeS001G026082F03LogP3 : Rat := ((202340178004064669455069046484137937198798521678667999115140625 : Rat) / 35760644246700977713872420160730105597492600204266408568536148835753489)
def q11EdgeS001G026082F03LogP4 : Rat := ((118788984671878591140918078961774053800632398176127523101866188745056890538687890625 : Rat) / 11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481)
def q11EdgeS001G026082F03LogP5 : Rat := ((69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625 : Rat) / 3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649)
def q11EdgeS001G026082F03LogP6 : Rat := ((40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625 : Rat) / 1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121)
theorem q11EdgeS001G026082F03LogH6_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 6 0 = q11EdgeS001G026082F03LogH6 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082F03LogH5_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 5 1 = q11EdgeS001G026082F03LogH5 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 329459305103496362871729 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH6)) = q11EdgeS001G026082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 5 0 q11EdgeS001G026082F03LogH6 q11EdgeS001G026082F03LogH5 q11EdgeS001G026082F03LogH6_exact hBridge32
theorem q11EdgeS001G026082F03LogH4_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 4 2 = q11EdgeS001G026082F03LogH4 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH4 = N3.frac (134419853210508584477372) (1208017452046153330529673) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3624052356138459991589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (1 : Int) * (3624052356138459991589019 : Int) = (587075616141309922225 : Int) * 329459305103496362871729 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH5) = N3.frac (587075616141309922225) (3624052356138459991589019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3624052356138459991589019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1208017452046153330529673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3624052356138459991589019 + (587075616141309922225 : Int) * 9) * (1208017452046153330529673 : Int) = (134419853210508584477372 : Int) * 9 * 3624052356138459991589019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH5)) = N3.frac (134419853210508584477372) (1208017452046153330529673) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1208017452046153330529673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1208017452046153330529673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (134419853210508584477372 : Int) * 1208017452046153330529673 = (134419853210508584477372 : Int) * 1208017452046153330529673 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH5)) = q11EdgeS001G026082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 4 1 q11EdgeS001G026082F03LogH5 q11EdgeS001G026082F03LogH4 q11EdgeS001G026082F03LogH5_exact hBridge32
theorem q11EdgeS001G026082F03LogH3_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 3 3 = q11EdgeS001G026082F03LogH3 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH3 = N3.frac (398544992631038203119447618343115295176074063517) (2785948132128153417404640638012076196532491202319) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH4 = N3.frac (134419853210508584477372) (1208017452046153330529673) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1208017452046153330529673 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (397992590304021916772091519716010885218927314617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (134419853210508584477372 : Int) * (397992590304021916772091519716010885218927314617 : Int) = (78914618145183763908014089586344279592392700 : Int) * 329459305103496362871729 * 1208017452046153330529673 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH4) = N3.frac (78914618145183763908014089586344279592392700) (397992590304021916772091519716010885218927314617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (397992590304021916772091519716010885218927314617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2785948132128153417404640638012076196532491202319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 397992590304021916772091519716010885218927314617 + (78914618145183763908014089586344279592392700 : Int) * 7) * (2785948132128153417404640638012076196532491202319 : Int) = (398544992631038203119447618343115295176074063517 : Int) * 7 * 397992590304021916772091519716010885218927314617 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH4)) = N3.frac (398544992631038203119447618343115295176074063517) (2785948132128153417404640638012076196532491202319) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2785948132128153417404640638012076196532491202319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2785948132128153417404640638012076196532491202319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (398544992631038203119447618343115295176074063517 : Int) * 2785948132128153417404640638012076196532491202319 = (398544992631038203119447618343115295176074063517 : Int) * 2785948132128153417404640638012076196532491202319 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH4)) = q11EdgeS001G026082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 3 2 q11EdgeS001G026082F03LogH4 q11EdgeS001G026082F03LogH3 q11EdgeS001G026082F03LogH4_exact hBridge32
theorem q11EdgeS001G026082F03LogH2_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 2 4 = q11EdgeS001G026082F03LogH2 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH2 = N3.frac (919026415900869597534697474319017694702014451651303177484436621684166176) (4589282678326625473280293920627030218344883692880855766295472433921697755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH3 = N3.frac (398544992631038203119447618343115295176074063517) (2785948132128153417404640638012076196532491202319) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2785948132128153417404640638012076196532491202319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917856535665325094656058784125406043668976738576171153259094486784339551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (398544992631038203119447618343115295176074063517 : Int) * (917856535665325094656058784125406043668976738576171153259094486784339551 : Int) = (233976047108900575727738038722330206607542615026404845068426979965325 : Int) * 329459305103496362871729 * 2785948132128153417404640638012076196532491202319 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH3) = N3.frac (233976047108900575727738038722330206607542615026404845068426979965325) (917856535665325094656058784125406043668976738576171153259094486784339551) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917856535665325094656058784125406043668976738576171153259094486784339551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4589282678326625473280293920627030218344883692880855766295472433921697755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 917856535665325094656058784125406043668976738576171153259094486784339551 + (233976047108900575727738038722330206607542615026404845068426979965325 : Int) * 5) * (4589282678326625473280293920627030218344883692880855766295472433921697755 : Int) = (919026415900869597534697474319017694702014451651303177484436621684166176 : Int) * 5 * 917856535665325094656058784125406043668976738576171153259094486784339551 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH3)) = N3.frac (919026415900869597534697474319017694702014451651303177484436621684166176) (4589282678326625473280293920627030218344883692880855766295472433921697755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4589282678326625473280293920627030218344883692880855766295472433921697755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4589282678326625473280293920627030218344883692880855766295472433921697755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (919026415900869597534697474319017694702014451651303177484436621684166176 : Int) * 4589282678326625473280293920627030218344883692880855766295472433921697755 = (919026415900869597534697474319017694702014451651303177484436621684166176 : Int) * 4589282678326625473280293920627030218344883692880855766295472433921697755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH3)) = q11EdgeS001G026082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 2 3 q11EdgeS001G026082F03LogH3 q11EdgeS001G026082F03LogH2 q11EdgeS001G026082F03LogH3_exact hBridge32
theorem q11EdgeS001G026082F03LogH1_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 1 5 = q11EdgeS001G026082F03LogH1 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH1 = N3.frac (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213) (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH2 = N3.frac (919026415900869597534697474319017694702014451651303177484436621684166176) (4589282678326625473280293920627030218344883692880855766295472433921697755) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4589282678326625473280293920627030218344883692880855766295472433921697755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (919026415900869597534697474319017694702014451651303177484436621684166176 : Int) * (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) = (107907599873028553052405397449395329093401879184166297367620926983682385075939137368907132320 : Int) * 329459305103496362871729 * 4589282678326625473280293920627030218344883692880855766295472433921697755 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH2) = N3.frac (107907599873028553052405397449395329093401879184166297367620926983682385075939137368907132320) (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 + (107907599873028553052405397449395329093401879184166297367620926983682385075939137368907132320 : Int) * 3) * (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) = (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213 : Int) * 3 * 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH2)) = N3.frac (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213) (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213 : Int) * 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 = (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213 : Int) * 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH2)) = q11EdgeS001G026082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 1 4 q11EdgeS001G026082F03LogH2 q11EdgeS001G026082F03LogH1 q11EdgeS001G026082F03LogH2_exact hBridge32
theorem q11EdgeS001G026082F03LogH0_exact : hsum (q11EdgeS001G026082F03LogY ^ 2) 0 6 = q11EdgeS001G026082F03LogH0 := by
  have hBridge1 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt2 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge6 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge8 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F03LogH0 = N3.frac (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916) (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F03LogH1 = N3.frac (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213) (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679) := rfl
  have hInt19 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (587075616141309922225 : Int) * (100906699741539872341002704690885132943938425703144282117554938306726355522511090794448571950213 : Int) * (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) = (59239862923550679235613951876310999886688165538460386782341609264248518751101374988226566234855059470254915602183925 : Int) * 329459305103496362871729 * 302396376425000531363850897880307212844535071471880347460561952139228019412305454971238994453679 := rfl
  have hBridge23 : ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH1) = N3.frac (59239862923550679235613951876310999886688165538460386782341609264248518751101374988226566234855059470254915602183925) (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 + (59239862923550679235613951876310999886688165538460386782341609264248518751101374988226566234855059470254915602183925 : Int) * 1) * (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) = (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916 : Int) * 1 * 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH1)) = N3.frac (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916) (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916 : Int) * 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 = (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916 : Int) * 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F03LogY ^ 2) * q11EdgeS001G026082F03LogH1)) = q11EdgeS001G026082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 0 5 q11EdgeS001G026082F03LogH1 q11EdgeS001G026082F03LogH0 q11EdgeS001G026082F03LogH1_exact hBridge32
theorem q11EdgeS001G026082F03LogP0_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F03LogP0 := by
  have hBridge1 : q11EdgeS001G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082F03LogP1_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F03LogP1 := by
  have hBridge1 : q11EdgeS001G026082F03LogP1 = N3.frac (587075616141309922225) (329459305103496362871729) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (587075616141309922225 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 1 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP0 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (587075616141309922225 : Int) * 329459305103496362871729 = (587075616141309922225 : Int) * 329459305103496362871729 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP0 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 0 q11EdgeS001G026082F03LogP0 q11EdgeS001G026082F03LogP1 q11EdgeS001G026082F03LogP0_exact hBridge19
theorem q11EdgeS001G026082F03LogP2_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F03LogP2 := by
  have hBridge1 : q11EdgeS001G026082F03LogP2 = N3.frac (344657779067698675294276425319235548950625) (108543433719278704574206778104366605059707449441) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP1 = N3.frac (587075616141309922225) (329459305103496362871729) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108543433719278704574206778104366605059707449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (587075616141309922225 : Int) * (587075616141309922225 : Int) * (108543433719278704574206778104366605059707449441 : Int) = (344657779067698675294276425319235548950625 : Int) * 329459305103496362871729 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP1 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (344657779067698675294276425319235548950625) (108543433719278704574206778104366605059707449441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108543433719278704574206778104366605059707449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108543433719278704574206778104366605059707449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (344657779067698675294276425319235548950625 : Int) * 108543433719278704574206778104366605059707449441 = (344657779067698675294276425319235548950625 : Int) * 108543433719278704574206778104366605059707449441 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP1 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 1 q11EdgeS001G026082F03LogP1 q11EdgeS001G026082F03LogP2 q11EdgeS001G026082F03LogP1_exact hBridge19
theorem q11EdgeS001G026082F03LogP3_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F03LogP3 := by
  have hBridge1 : q11EdgeS001G026082F03LogP3 = N3.frac (202340178004064669455069046484137937198798521678667999115140625) (35760644246700977713872420160730105597492600204266408568536148835753489) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP2 = N3.frac (344657779067698675294276425319235548950625) (108543433719278704574206778104366605059707449441) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (108543433719278704574206778104366605059707449441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35760644246700977713872420160730105597492600204266408568536148835753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (344657779067698675294276425319235548950625 : Int) * (587075616141309922225 : Int) * (35760644246700977713872420160730105597492600204266408568536148835753489 : Int) = (202340178004064669455069046484137937198798521678667999115140625 : Int) * 108543433719278704574206778104366605059707449441 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP2 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (202340178004064669455069046484137937198798521678667999115140625) (35760644246700977713872420160730105597492600204266408568536148835753489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35760644246700977713872420160730105597492600204266408568536148835753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35760644246700977713872420160730105597492600204266408568536148835753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202340178004064669455069046484137937198798521678667999115140625 : Int) * 35760644246700977713872420160730105597492600204266408568536148835753489 = (202340178004064669455069046484137937198798521678667999115140625 : Int) * 35760644246700977713872420160730105597492600204266408568536148835753489 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP2 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 2 q11EdgeS001G026082F03LogP2 q11EdgeS001G026082F03LogP3 q11EdgeS001G026082F03LogP2_exact hBridge19
theorem q11EdgeS001G026082F03LogP4_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F03LogP4 := by
  have hBridge1 : q11EdgeS001G026082F03LogP4 = N3.frac (118788984671878591140918078961774053800632398176127523101866188745056890538687890625) (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP3 = N3.frac (202340178004064669455069046484137937198798521678667999115140625) (35760644246700977713872420160730105597492600204266408568536148835753489) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (35760644246700977713872420160730105597492600204266408568536148835753489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202340178004064669455069046484137937198798521678667999115140625 : Int) * (587075616141309922225 : Int) * (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 : Int) = (118788984671878591140918078961774053800632398176127523101866188745056890538687890625 : Int) * 35760644246700977713872420160730105597492600204266408568536148835753489 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP3 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (118788984671878591140918078961774053800632398176127523101866188745056890538687890625) (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118788984671878591140918078961774053800632398176127523101866188745056890538687890625 : Int) * 11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 = (118788984671878591140918078961774053800632398176127523101866188745056890538687890625 : Int) * 11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP3 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 3 q11EdgeS001G026082F03LogP3 q11EdgeS001G026082F03LogP4 q11EdgeS001G026082F03LogP3_exact hBridge19
theorem q11EdgeS001G026082F03LogP5_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F03LogP5 := by
  have hBridge1 : q11EdgeS001G026082F03LogP5 = N3.frac (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625) (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP4 = N3.frac (118788984671878591140918078961774053800632398176127523101866188745056890538687890625) (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (118788984671878591140918078961774053800632398176127523101866188745056890538687890625 : Int) * (587075616141309922225 : Int) * (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 : Int) = (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625 : Int) * 11781677003571449273916268748583397903033833953449883667294621511917974782297615128749571212481 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP4 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625) (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625 : Int) * 3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 = (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625 : Int) * 3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP4 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 4 q11EdgeS001G026082F03LogP4 q11EdgeS001G026082F03LogP5 q11EdgeS001G026082F03LogP4_exact hBridge19
theorem q11EdgeS001G026082F03LogP6_exact : (q11EdgeS001G026082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F03LogP6 := by
  have hBridge1 : q11EdgeS001G026082F03LogP6 = N3.frac (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625) (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121) := rfl
  have hBridge2 : q11EdgeS001G026082F03LogP5 = N3.frac (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625) (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649) := rfl
  have hBridge3 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hInt4 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge8 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge10 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge9.trans hBridge8
  have hInt11 : (3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69738116367043743956436504870785850841008106639397671961666135648283142851965924775634824177768056640625 : Int) * (587075616141309922225 : Int) * (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 : Int) = (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625 : Int) * 3881583118550492914026344049665717219866413702285288473065658580849670536840821731813608656811257553826447457606849649 * 329459305103496362871729 := rfl
  have hBridge15 : (q11EdgeS001G026082F03LogP5 * (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625) (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625 : Int) * 1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 = (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625 : Int) * 1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 := rfl
  have hBridge19 : (q11EdgeS001G026082F03LogP5 * (q11EdgeS001G026082F03LogY ^ 2)) = q11EdgeS001G026082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03LogY ^ 2) 5 q11EdgeS001G026082F03LogP5 q11EdgeS001G026082F03LogP6 q11EdgeS001G026082F03LogP5_exact hBridge19
def q11EdgeS001G026082F03LogPositive : QI := ⟨((1951749735425 : Rat) / 549755813888), ((975874867713 : Rat) / 274877906944)⟩
theorem q11EdgeS001G026082F03LogPositive_exact : logPos q11EdgeS001G026082F03LogArgument q11EdgeS001G026082F03LogK = q11EdgeS001G026082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082F03LogArgument q11EdgeS001G026082F03LogK q11EdgeS001G026082F03LogDown q11EdgeS001G026082F03LogUp q11EdgeS001G026082F03LogY q11EdgeS001G026082F03LogH0 q11EdgeS001G026082F03LogP6 q11EdgeS001G026082F03LogPositive
    q11EdgeS001G026082F03LogDown_exact q11EdgeS001G026082F03LogUp_exact q11EdgeS001G026082F03LogY_exact q11EdgeS001G026082F03LogH0_exact q11EdgeS001G026082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03LogDown = N3.frac (299107550279) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G026082F03LogUp = N3.frac (1196430201117) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082F03LogY = N3.frac (24229643335) (573985457223) := rfl
  have hBridge7 : q11EdgeS001G026082F03LogH0 = N3.frac (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916) (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991) := rfl
  have hBridge8 : q11EdgeS001G026082F03LogP6 = N3.frac (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625) (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (299107550279 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299107550278 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (573985457223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573985457222 rfl
  have hInt15 : (0 : Int) * 573985457223 ≤ (24229643335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24229643335 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G026082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24229643335 : Int) * (99686539905719535472578444559963052976457973190860864528800911851072458964332192491537515424390465607682406327511324916 : Int) * (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) = (2415369307215828871042456384496975794397286842031550629142598929374260317947192510528519004505042141448728741270146600887978834860 : Int) * 573985457223 * 99627300042795984793342830608086741976571285025322404142018570241808210445581091116549288858155610548212151411909140991 := rfl
  have hBridge21 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0) = N3.frac (2415369307215828871042456384496975794397286842031550629142598929374260317947192510528519004505042141448728741270146600887978834860) (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2415369307215828871042456384496975794397286842031550629142598929374260317947192510528519004505042141448728741270146600887978834860 : Int) * (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) = (4830738614431657742084912768993951588794573684063101258285197858748520635894385021057038009010084282897457482540293201775957669720 : Int) * 1 * 57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) = N3.frac (4830738614431657742084912768993951588794573684063101258285197858748520635894385021057038009010084282897457482540293201775957669720) (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (734026192915491796020446565576504238930063227529265943064620944324720972420069701293244443737381652869258528826209642727258447476494427857068397576402983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24229643335 : Int) * (40941547634716575882116189273560460078010534523291384525668866117804490242109082969855345713610032936979766157976113525390625 : Int) * (734026192915491796020446565576504238930063227529265943064620944324720972420069701293244443737381652869258528826209642727258447476494427857068397576402983 : Int) = (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 573985457223 * 1278823676939107737816823362553160696335740771645362002591130488776301650135631281879322367357981275383478408261646875985067325724638375673121 := rfl
  have hBridge31 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) = N3.frac (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375) (734026192915491796020446565576504238930063227529265943064620944324720972420069701293244443737381652869258528826209642727258447476494427857068397576402983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (573985457223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (24229643335 : Int) * (24229643335 : Int) * (329459305103496362871729 : Int) = (587075616141309922225 : Int) * 573985457223 * 573985457223 := rfl
  have hBridge36 : (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) = N3.frac (587075616141309922225) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G026082F03LogY ^ 2) = (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogY) := pow_two q11EdgeS001G026082F03LogY
  have hBridge38 : (q11EdgeS001G026082F03LogY ^ 2) = N3.frac (587075616141309922225) (329459305103496362871729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 329459305103496362871729 - (587075616141309922225 : Int) * 1) * (329459305103496362871729 : Int) = (328872229487355052949504 : Int) * 1 * 329459305103496362871729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2)) = N3.frac (328872229487355052949504) (329459305103496362871729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (734026192915491796020446565576504238930063227529265943064620944324720972420069701293244443737381652869258528826209642727258447476494427857068397576402983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (329459305103496362871729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (732718204727589953799913056317145239901678110642189019203943765012890707200021018951992857163605785514178028911509887557613472095669928509324102790545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (328872229487355052949504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 329459305103496362871729 * (732718204727589953799913056317145239901678110642189019203943765012890707200021018951992857163605785514178028911509887557613472095669928509324102790545408 : Int) = (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 734026192915491796020446565576504238930063227529265943064620944324720972420069701293244443737381652869258528826209642727258447476494427857068397576402983 * (328872229487355052949504 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))) = N3.frac (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375) (732718204727589953799913056317145239901678110642189019203943765012890707200021018951992857163605785514178028911509887557613472095669928509324102790545408) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (732718204727589953799913056317145239901678110642189019203943765012890707200021018951992857163605785514178028911509887557613472095669928509324102790545408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * (366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 : Int) = (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 1 * 732718204727589953799913056317145239901678110642189019203943765012890707200021018951992857163605785514178028911509887557613472095669928509324102790545408 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2)))) = N3.frac (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375) (366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G026082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G026082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G026082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G026082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1196430201117 : Int) * 274877906944 - (299107550279 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1196430201116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (299107550279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1196430201116 : Int) = (1 : Int) * 1099511627776 * (299107550279 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) / q11EdgeS001G026082F03LogDown) = N3.frac (1) (1196430201116) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4830738614431657742084912768993951588794573684063101258285197858748520635894385021057038009010084282897457482540293201775957669720 : Int) * 366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 - (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993) * (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) = (2383043667298193508155259323009019122738453846119156077769229724609031798792181438525959992965709119401918093798412657673716177399987451857210611694181445 : Int) * 57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 * 366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) = N3.frac (2383043667298193508155259323009019122738453846119156077769229724609031798792181438525959992965709119401918093798412657673716177399987451857210611694181445) (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G026082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2383043667298193508155259323009019122738453846119156077769229724609031798792181438525959992965709119401918093798412657673716177399987451857210611694181445 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) * (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Int) = (9551071504071606976130208156959074512144769727185194286303615699440084771528635502514823318921312390204769609234702881717695107425528581483518737651064404565756851459893 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogK : Rat) * L2.lo)) = N3.frac (9551071504071606976130208156959074512144769727185194286303615699440084771528635502514823318921312390204769609234702881717695107425528581483518737651064404565756851459893) (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4830738614431657742084912768993951588794573684063101258285197858748520635894385021057038009010084282897457482540293201775957669720 : Int) * 366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 + (991999096772095497436138271127722693248701527872054497335294778348268891827790878523517583183892153340622266119464496169684310302734375 : Int) * 57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993) * (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) = (2383043667298193660923120225911725727903747599788450838069265016905424388427577304159369334445504412023625904117804272129545159797519861988594398315275195 : Int) * 57184621366957260798915439793171707714666695789112333274442118066401027342882267144455767147263947712998273413369173299052306327993 * 366359102363794976899956528158572619950839055321094509601971882506445353600010509475996428581802892757089014455754943778806736047834964254662051395272704 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) = N3.frac (2383043667298193660923120225911725727903747599788450838069265016905424388427577304159369334445504412023625904117804272129545159797519861988594398315275195) (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1196430201116 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2383043667298193660923120225911725727903747599788450838069265016905424388427577304159369334445504412023625904117804272129545159797519861988594398315275195 : Int) * 1196430201116 + (1 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) * (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) = (2383043667321771844469221753927189853937136030708159416432908381796686611442632968369783521558826603474770531763293703657374301092942526001916361609700283 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 * 1196430201116 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) / q11EdgeS001G026082F03LogDown)) = N3.frac (2383043667321771844469221753927189853937136030708159416432908381796686611442632968369783521558826603474770531763293703657374301092942526001916361609700283) (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G026082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2383043667321771844469221753927189853937136030708159416432908381796686611442632968369783521558826603474770531763293703657374301092942526001916361609700283 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208) * (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Int) = (9551071504073855581520281044887868590714674574132869399728370003704751920008784838815559268411775792973964313573623013371970753087685709579102304630847968106982751135947 : Int) * 28209650882012213221296652668210091736214607259724277239351834952996292227200809229651725000798822742295854113093130670968118675683292247608977957435998208 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) / q11EdgeS001G026082F03LogDown)) + ((q11EdgeS001G026082F03LogK : Rat) * L2.hi)) = N3.frac (9551071504073855581520281044887868590714674574132869399728370003704751920008784838815559268411775792973964313573623013371970753087685709579102304630847968106982751135947) (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3903499470850 : Int) * 2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 ≤ (9551071504071606976130208156959074512144769727185194286303615699440084771528635502514823318921312390204769609234702881717695107425528581483518737651064404565756851459893 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1933182874367051082622417828363591209720796761696533062501682911489943455942886554336571354788405741385679659351915283563172070872188228241212395427522178091594408787968 rfl
  have hInt114 : (9551071504071606976130208156959074512144769727185194286303615699440084771528635502514823318921312390204769609234702881717695107425528581483518737651064404565756851459893 : Int) * 1099511627776 < ((3903499470850 : Int)+1) * 2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 757099077729145399205952520396068723008410015849803801907938799573087953053772651066921096001887260008196808647841593474650526219800549645080821033277821908405591212031 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogK : Rat) * L2.lo))) = N3.frac (3903499470850) 1099511627776 := root129_rdn_cert (3903499470850 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3903499470852 : Int)-1) * 2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 < (9551071504073855581520281044887868590714674574132869399728370003704751920008784838815559268411775792973964313573623013371970753087685709579102304630847968106982751135947 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1715268694935783038667645988710047749861999044607231372998616348668193226534457439953412671311288136356927136600997238717126749636630096933069212349938013439799037263871 rfl
  have hInt118 : (9551071504073855581520281044887868590714674574132869399728370003704751920008784838815559268411775792973964313573623013371970753087685709579102304630847968106982751135947 : Int) * 1099511627776 ≤ (3903499470852 : Int) * 2690281952096196481828370348759659932729206777546336864409621711063031408996659205403492450790293001393876467999756877037822597091988777886293216460800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 975013257160413443160724360049612182867207732939105491411005362394838182462201765450079779479004865036949331398759638320695847455358680953224004110861986560200962736128 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) / q11EdgeS001G026082F03LogDown)) + ((q11EdgeS001G026082F03LogK : Rat) * L2.hi))) = N3.frac (3903499470852) 1099511627776 := root129_rup_cert (3903499470852 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G026082F03LogPositive.lo = N3.frac (1951749735425) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G026082F03LogPositive.hi = N3.frac (975874867713) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3903499470850 : Int) * 549755813888 = (1951749735425 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogK : Rat) * L2.lo))) = q11EdgeS001G026082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3903499470852 : Int) * 274877906944 = (975874867713 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G026082F03LogY * q11EdgeS001G026082F03LogP6) / ((1 : Rat) - (q11EdgeS001G026082F03LogY ^ 2))))) + ((q11EdgeS001G026082F03LogUp - q11EdgeS001G026082F03LogDown) / q11EdgeS001G026082F03LogDown)) + ((q11EdgeS001G026082F03LogK : Rat) * L2.hi))) = q11EdgeS001G026082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G026082F03LogValue : QI := ⟨((1951749735425 : Rat) / 549755813888), ((975874867713 : Rat) / 274877906944)⟩
theorem q11EdgeS001G026082F03LogValue_exact : logI q11EdgeS001G026082F03LogArgument = q11EdgeS001G026082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082F03LogArgument q11EdgeS001G026082F03LogK q11EdgeS001G026082F03LogPositive q11EdgeS001G026082F03LogValue q11EdgeS001G026082F03LogK_exact q11EdgeS001G026082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03LogArgument = N3.frac (875060617606220482200576332111668683761432361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (875060617606220482200576332111668683761432361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 875060617606220482200576332111668683761432360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F03LogPositive.lo = N3.frac (1951749735425) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G026082F03LogPositive.hi = N3.frac (975874867713) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G026082F03LogValue.lo = N3.frac (1951749735425) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G026082F03LogValue.hi = N3.frac (975874867713) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1951749735425 : Int) * 549755813888 = (1951749735425 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G026082F03LogPositive.lo = q11EdgeS001G026082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (975874867713 : Int) * 274877906944 = (975874867713 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G026082F03LogPositive.hi = q11EdgeS001G026082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082F03AtanMagnitude : Rat := ((9858549378330687145327 : Rat) / 194837539550000000000)
def q11EdgeS001G026082F03AtanReduced : Rat := ((194837539550000000000 : Rat) / 9858549378330687145327)
def q11EdgeS001G026082F03AtanRatio : Rat := ((194837539550000000000 : Rat) / 9858549378330687145327)
def q11EdgeS001G026082F03AtanDown : Rat := ((21729986029 : Rat) / 1099511627776)
def q11EdgeS001G026082F03AtanUp : Rat := ((10864993015 : Rat) / 549755813888)
def q11EdgeS001G026082F03AtanIndex : Nat := 0
theorem q11EdgeS001G026082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082F03AtanArgument = q11EdgeS001G026082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082F03AtanArgument = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (0 : Int) * 194837539550000000000 ≤ (9858549378330687145327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9858549378330687145327 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082F03AtanMagnitude = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9858549378330687145327 : Int) * 194837539550000000000 = (9858549378330687145327 : Int) * 194837539550000000000 := rfl
  have hBridge11 : q11EdgeS001G026082F03AtanArgument = q11EdgeS001G026082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082F03AtanMagnitude = q11EdgeS001G026082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G026082F03AtanMagnitude = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt5 : (1 : Int) * 194837539550000000000 < (9858549378330687145327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9663711838780687145326 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (194837539550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 194837539550000000000 * (9858549378330687145327 : Int) = (194837539550000000000 : Int) * 1 * (9858549378330687145327 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082F03AtanMagnitude) = N3.frac (194837539550000000000) (9858549378330687145327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082F03AtanReduced = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hInt14 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (194837539550000000000 : Int) * 9858549378330687145327 = (194837539550000000000 : Int) * 9858549378330687145327 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082F03AtanMagnitude) = q11EdgeS001G026082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082F03AtanIndex_exact : atIdx q11EdgeS001G026082F03AtanReduced = q11EdgeS001G026082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G026082F03AtanReduced = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9858549378330687145327 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9858549378330687145326 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (194837539550000000000 : Int) * 8 < (1 : Int) * 9858549378330687145327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8299849061930687145326 rfl
  have hBridge13 : q11EdgeS001G026082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082F03AtanIndex]
theorem q11EdgeS001G026082F03AtanRatio_exact : (q11EdgeS001G026082F03AtanReduced - (q11EdgeS001G026082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082F03AtanReduced * ((q11EdgeS001G026082F03AtanIndex : Rat) / 4)) = q11EdgeS001G026082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G026082F03AtanReduced = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((194837539550000000000 : Int) * 1 - (0 : Int) * 9858549378330687145327) * (9858549378330687145327 : Int) = (194837539550000000000 : Int) * 9858549378330687145327 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082F03AtanReduced - ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (194837539550000000000) (9858549378330687145327) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (194837539550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9858549378330687145327 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082F03AtanReduced * ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082F03AtanReduced * ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (194837539550000000000 : Int) * 1 * (9858549378330687145327 : Int) = (194837539550000000000 : Int) * 9858549378330687145327 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F03AtanReduced - ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F03AtanReduced * ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (194837539550000000000) (9858549378330687145327) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082F03AtanRatio = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hInt35 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9858549378330687145327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (194837539550000000000 : Int) * 9858549378330687145327 = (194837539550000000000 : Int) * 9858549378330687145327 := rfl
  have hBridge38 : ((q11EdgeS001G026082F03AtanReduced - ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F03AtanReduced * ((q11EdgeS001G026082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082F03AtanDown_exact : rdn q11EdgeS001G026082F03AtanRatio = q11EdgeS001G026082F03AtanDown := by
  have hBridge1 : q11EdgeS001G026082F03AtanRatio = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hInt2 : 0 < (9858549378330687145327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21729986029 : Int) * 9858549378330687145327 ≤ (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5158811530874397363517 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 < ((21729986029 : Int)+1) * 9858549378330687145327 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4699737847456289781809 rfl
  have hBridge5 : (rdn q11EdgeS001G026082F03AtanRatio) = N3.frac (21729986029) 1099511627776 := root129_rdn_cert (21729986029 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21729986029 : Int) * 1099511627776 = (21729986029 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082F03AtanRatio) = q11EdgeS001G026082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082F03AtanUp_exact : rup q11EdgeS001G026082F03AtanRatio = q11EdgeS001G026082F03AtanUp := by
  have hBridge1 : q11EdgeS001G026082F03AtanRatio = N3.frac (194837539550000000000) (9858549378330687145327) := rfl
  have hInt2 : 0 < (9858549378330687145327 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21729986030 : Int)-1) * 9858549378330687145327 < (194837539550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5158811530874397363516 rfl
  have hInt4 : (194837539550000000000 : Int) * 1099511627776 ≤ (21729986030 : Int) * 9858549378330687145327 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4699737847456289781810 rfl
  have hBridge5 : (rup q11EdgeS001G026082F03AtanRatio) = N3.frac (21729986030) 1099511627776 := root129_rup_cert (21729986030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F03AtanUp = N3.frac (10864993015) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21729986030 : Int) * 549755813888 = (10864993015 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082F03AtanRatio) = q11EdgeS001G026082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082F03AtanH0 : Rat := ((8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G026082F03AtanH1 : Rat := ((2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G026082F03AtanH2 : Rat := ((1224083515279052916969290743459457973486872971291242083303935949699054075293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G026082F03AtanH3 : Rat := ((144644721042584496257202934260961483345002398306095 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082F03AtanH4 : Rat := ((13293934285125536105068367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F03AtanP1 : Rat := ((472192292820535188841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082F03AtanP2 : Rat := ((222965561399114047644247223270335530923281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082F03AtanP3 : Rat := ((105282619657065477954195922224523736489115586009618370418307321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082F03AtanP4 : Rat := ((49713641570022096231252644145299675132011254532188212080604119876898217800307804961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082F03AtanP5 : Rat := ((23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082F03AtanP6 : Rat := ((11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082F03AtanH6_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 6 0 = q11EdgeS001G026082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082F03AtanH5_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 5 1 = q11EdgeS001G026082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-472192292820535188841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH6)) = q11EdgeS001G026082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 5 0 q11EdgeS001G026082F03AtanH6 q11EdgeS001G026082F03AtanH5 q11EdgeS001G026082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_80891a6c9dc9e2ba : q11EdgeS001G026082F03AtanH4 = N3.frac (13293934285125536105068367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanH4_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 4 2 = q11EdgeS001G026082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH4 = N3.frac (13293934285125536105068367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80891a6c9dc9e2ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-472192292820535188841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-472192292820535188841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH5) = N3.frac (-472192292820535188841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-472192292820535188841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293934285125536105068367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH5)) = N3.frac (13293934285125536105068367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293934285125536105068367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293934285125536105068367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH5)) = q11EdgeS001G026082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 4 1 q11EdgeS001G026082F03AtanH5 q11EdgeS001G026082F03AtanH4 q11EdgeS001G026082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c8870661559c0af6 : q11EdgeS001G026082F03AtanH3 = N3.frac (144644721042584496257202934260961483345002398306095) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanH3_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 3 3 = q11EdgeS001G026082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH3 = N3.frac (144644721042584496257202934260961483345002398306095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8870661559c0af6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH4 = N3.frac (13293934285125536105068367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80891a6c9dc9e2ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-472192292820535188841 : Int) * (13293934285125536105068367 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6277293310698949280266311135790800133560492647 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH4) = N3.frac (-6277293310698949280266311135790800133560492647) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6277293310698949280266311135790800133560492647 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144644721042584496257202934260961483345002398306095 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH4)) = N3.frac (144644721042584496257202934260961483345002398306095) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144644721042584496257202934260961483345002398306095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144644721042584496257202934260961483345002398306095 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH4)) = q11EdgeS001G026082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 3 2 q11EdgeS001G026082F03AtanH4 q11EdgeS001G026082F03AtanH3 q11EdgeS001G026082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9a648bcc7fb46f28 : q11EdgeS001G026082F03AtanH2 = N3.frac (1224083515279052916969290743459457973486872971291242083303935949699054075293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanH2_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 2 4 = q11EdgeS001G026082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH2 = N3.frac (1224083515279052916969290743459457973486872971291242083303935949699054075293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a648bcc7fb46f28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH3 = N3.frac (144644721042584496257202934260961483345002398306095) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8870661559c0af6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-472192292820535188841 : Int) * (144644721042584496257202934260961483345002398306095 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-68300122473484686386884911076911596314673848712370934867429559346285895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH3) = N3.frac (-68300122473484686386884911076911596314673848712370934867429559346285895) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-68300122473484686386884911076911596314673848712370934867429559346285895 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224083515279052916969290743459457973486872971291242083303935949699054075293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH3)) = N3.frac (1224083515279052916969290743459457973486872971291242083303935949699054075293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224083515279052916969290743459457973486872971291242083303935949699054075293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224083515279052916969290743459457973486872971291242083303935949699054075293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH3)) = q11EdgeS001G026082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 2 3 q11EdgeS001G026082F03AtanH3 q11EdgeS001G026082F03AtanH2 q11EdgeS001G026082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9d7e12142f7fba66 : q11EdgeS001G026082F03AtanH1 = N3.frac (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanH1_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 1 5 = q11EdgeS001G026082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH1 = N3.frac (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d7e12142f7fba66
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH2 = N3.frac (1224083515279052916969290743459457973486872971291242083303935949699054075293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9a648bcc7fb46f28
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-472192292820535188841 : Int) * (1224083515279052916969290743459457973486872971291242083303935949699054075293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-578002801683436614819667883805534343160781414129416283575178543142834391729424254345612387405413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH2) = N3.frac (-578002801683436614819667883805534343160781414129416283575178543142834391729424254345612387405413) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-578002801683436614819667883805534343160781414129416283575178543142834391729424254345612387405413 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH2)) = N3.frac (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH2)) = q11EdgeS001G026082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 1 4 q11EdgeS001G026082F03AtanH2 q11EdgeS001G026082F03AtanH1 q11EdgeS001G026082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5153076b22985378 : q11EdgeS001G026082F03AtanH0 = N3.frac (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanH0_exact : hsum (-q11EdgeS001G026082F03AtanDown ^ 2) 0 6 = q11EdgeS001G026082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge8 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (-472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F03AtanH0 = N3.frac (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5153076b22985378
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F03AtanH1 = N3.frac (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9d7e12142f7fba66
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-472192292820535188841 : Int) * (2466487023686967708551430402742027158022962941907804533005257878491520948884910411022175598024339867 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1164656162926846968585750010556157884547706998486031520880407670997153869993923865205810630941031495749268983283209824147 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH1) = N3.frac (-1164656162926846968585750010556157884547706998486031520880407670997153869993923865205810630941031495749268983283209824147) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1164656162926846968585750010556157884547706998486031520880407670997153869993923865205810630941031495749268983283209824147 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH1)) = N3.frac (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F03AtanDown ^ 2)) * q11EdgeS001G026082F03AtanH1)) = q11EdgeS001G026082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F03AtanDown ^ 2) 0 5 q11EdgeS001G026082F03AtanH1 q11EdgeS001G026082F03AtanH0 q11EdgeS001G026082F03AtanH1_exact hBridge33
theorem q11EdgeS001G026082F03AtanP0_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0491d81ba1e275c4 : q11EdgeS001G026082F03AtanP1 = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP1_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP1 = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0491d81ba1e275c4
  have hBridge2 : q11EdgeS001G026082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP0 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (472192292820535188841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (472192292820535188841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP0 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 0 q11EdgeS001G026082F03AtanP0 q11EdgeS001G026082F03AtanP1 q11EdgeS001G026082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08063dcf4aaf557b : q11EdgeS001G026082F03AtanP2 = N3.frac (222965561399114047644247223270335530923281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP2_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP2 = N3.frac (222965561399114047644247223270335530923281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08063dcf4aaf557b
  have hBridge2 : q11EdgeS001G026082F03AtanP1 = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0491d81ba1e275c4
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (472192292820535188841 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (222965561399114047644247223270335530923281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP1 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (222965561399114047644247223270335530923281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (222965561399114047644247223270335530923281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (222965561399114047644247223270335530923281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP1 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 1 q11EdgeS001G026082F03AtanP1 q11EdgeS001G026082F03AtanP2 q11EdgeS001G026082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1af115bec6587537 : q11EdgeS001G026082F03AtanP3 = N3.frac (105282619657065477954195922224523736489115586009618370418307321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP3_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP3 = N3.frac (105282619657065477954195922224523736489115586009618370418307321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1af115bec6587537
  have hBridge2 : q11EdgeS001G026082F03AtanP2 = N3.frac (222965561399114047644247223270335530923281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_08063dcf4aaf557b
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (222965561399114047644247223270335530923281 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (105282619657065477954195922224523736489115586009618370418307321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP2 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (105282619657065477954195922224523736489115586009618370418307321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105282619657065477954195922224523736489115586009618370418307321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (105282619657065477954195922224523736489115586009618370418307321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP2 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 2 q11EdgeS001G026082F03AtanP2 q11EdgeS001G026082F03AtanP3 q11EdgeS001G026082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7234c9a046dd4c82 : q11EdgeS001G026082F03AtanP4 = N3.frac (49713641570022096231252644145299675132011254532188212080604119876898217800307804961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP4_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP4 = N3.frac (49713641570022096231252644145299675132011254532188212080604119876898217800307804961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7234c9a046dd4c82
  have hBridge2 : q11EdgeS001G026082F03AtanP3 = N3.frac (105282619657065477954195922224523736489115586009618370418307321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1af115bec6587537
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105282619657065477954195922224523736489115586009618370418307321 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (49713641570022096231252644145299675132011254532188212080604119876898217800307804961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP3 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (49713641570022096231252644145299675132011254532188212080604119876898217800307804961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49713641570022096231252644145299675132011254532188212080604119876898217800307804961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (49713641570022096231252644145299675132011254532188212080604119876898217800307804961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP3 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 3 q11EdgeS001G026082F03AtanP3 q11EdgeS001G026082F03AtanP4 q11EdgeS001G026082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d64a92dbe3c6f996 : q11EdgeS001G026082F03AtanP5 = N3.frac (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP5_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP5 = N3.frac (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d64a92dbe3c6f996
  have hBridge2 : q11EdgeS001G026082F03AtanP4 = N3.frac (49713641570022096231252644145299675132011254532188212080604119876898217800307804961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7234c9a046dd4c82
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49713641570022096231252644145299675132011254532188212080604119876898217800307804961 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP4 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP4 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 4 q11EdgeS001G026082F03AtanP4 q11EdgeS001G026082F03AtanP5 q11EdgeS001G026082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6911dd149e9d857a : q11EdgeS001G026082F03AtanP6 = N3.frac (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanP6_exact : (q11EdgeS001G026082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G026082F03AtanP6 = N3.frac (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6911dd149e9d857a
  have hBridge2 : q11EdgeS001G026082F03AtanP5 = N3.frac (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d64a92dbe3c6f996
  have hBridge3 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21729986029 : Int) * (21729986029 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (472192292820535188841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F03AtanDown ^ 2) = (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanDown) := pow_two q11EdgeS001G026082F03AtanDown
  have hBridge10 : (q11EdgeS001G026082F03AtanDown ^ 2) = N3.frac (472192292820535188841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23474398397407004383711616525682997397183838824330145979428919821827986330395821546135472983600331640201 : Int) * (472192292820535188841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F03AtanP5 * (q11EdgeS001G026082F03AtanDown ^ 2)) = N3.frac (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F03AtanP5 * (q11EdgeS001G026082F03AtanDown ^ 2)) = q11EdgeS001G026082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F03AtanDown ^ 2) 5 q11EdgeS001G026082F03AtanP5 q11EdgeS001G026082F03AtanP6 q11EdgeS001G026082F03AtanP5_exact hBridge19
def q11EdgeS001G026082F03AtanSeries : QI := ⟨((3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Rat) / (45045 * 2 ^ 520)), ((3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082F03AtanShifted : QI := ⟨((3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Rat) / (45045 * 2 ^ 520)), ((3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082F03AtanPositive : QI := ⟨((4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G026082F03AtanValue : QI := ⟨((1705381668645 : Rat) / 1099511627776), ((1705381668647 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3e62bd4a3035c31f : q11EdgeS001G026082F03AtanSeries.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7dea0af8b5408dae : q11EdgeS001G026082F03AtanSeries.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanSeries_exact : atser q11EdgeS001G026082F03AtanRatio = q11EdgeS001G026082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082F03AtanRatio q11EdgeS001G026082F03AtanDown q11EdgeS001G026082F03AtanUp q11EdgeS001G026082F03AtanH0 q11EdgeS001G026082F03AtanP6 q11EdgeS001G026082F03AtanSeries
    q11EdgeS001G026082F03AtanDown_exact q11EdgeS001G026082F03AtanUp_exact q11EdgeS001G026082F03AtanH0_exact q11EdgeS001G026082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03AtanDown = N3.frac (21729986029) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082F03AtanUp = N3.frac (10864993015) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082F03AtanH0 = N3.frac (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5153076b22985378
  have hBridge7 : q11EdgeS001G026082F03AtanP6 = N3.frac (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6911dd149e9d857a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (21729986029 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21729986029 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21729986029 : Int) * (8946331171408211416189174180979879986667882865154773440437354262742346856418360815526515338484736554429655221902286854723693 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (194403651365507638329669059373740309640389800922821717783363971779114792416643049500472224584327531357502006035223588156296201545285097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) = N3.frac (194403651365507638329669059373740309640389800922821717783363971779114792416643049500472224584327531357502006035223588156296201545285097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21729986029 : Int) * (11084430001854310178744059781012257496792945795620189666036170258312994122434547080522794781265925927513981349154554802197041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) = N3.frac (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat)) = N3.frac (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((194403651365507638329669059373740309640389800922821717783363971779114792416643049500472224584327531357502006035223588156296201545285097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) - ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat))) = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((194403651365507638329669059373740309640389800922821717783363971779114792416643049500472224584327531357502006035223588156296201545285097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (240864509079722604277540911808137154883061224444581010833296155521806683389661823526703068612942681338627681419295046813456559435140189 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3055254716320598295623135692025894864450312980739851752388585167888791118740943942044132422278738234249823422809501156407378187493272334551758865397263407322821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) + ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat))) = N3.frac (3055254716320598295623135692025894864450312980739851752388585167888791118740943942044132422278738234249823422809501156407378187493272334551758865397263407322821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10864993015 : Int) * 1099511627776 - (21729986029 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082F03AtanUp - q11EdgeS001G026082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3055254716320598295623135692025894864450312980739851752388585167888791118740943942044132422278738234249823422809501156407378187493272334551758865397263407322821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) + ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F03AtanUp - q11EdgeS001G026082F03AtanDown)) = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082F03AtanSeries.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e62bd4a3035c31f
  have hBridge52 : q11EdgeS001G026082F03AtanSeries.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dea0af8b5408dae
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) - ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat))) = q11EdgeS001G026082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanH0) + ((q11EdgeS001G026082F03AtanDown * q11EdgeS001G026082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F03AtanUp - q11EdgeS001G026082F03AtanDown)) = q11EdgeS001G026082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a1362a2c042646ae : q11EdgeS001G026082F03AtanShifted.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a594e13730bd371 : q11EdgeS001G026082F03AtanShifted.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanShifted_exact : atanS q11EdgeS001G026082F03AtanReduced = q11EdgeS001G026082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082F03AtanReduced q11EdgeS001G026082F03AtanRatio q11EdgeS001G026082F03AtanIndex q11EdgeS001G026082F03AtanSeries q11EdgeS001G026082F03AtanShifted
    q11EdgeS001G026082F03AtanIndex_exact q11EdgeS001G026082F03AtanRatio_exact q11EdgeS001G026082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03AtanSeries.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e62bd4a3035c31f
  have hBridge5 : q11EdgeS001G026082F03AtanSeries.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7dea0af8b5408dae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082F03AtanSeries.lo) = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082F03AtanSeries.hi) = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082F03AtanShifted.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1362a2c042646ae
  have hBridge17 : q11EdgeS001G026082F03AtanShifted.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a594e13730bd371
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082F03AtanSeries.lo) = q11EdgeS001G026082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082F03AtanSeries.hi) = q11EdgeS001G026082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a3f406c8d92e4dbe : q11EdgeS001G026082F03AtanPositive.lo = N3.frac (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_99f3733cf63d40b0 : q11EdgeS001G026082F03AtanPositive.hi = N3.frac (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F03AtanPositive_exact : atanP q11EdgeS001G026082F03AtanMagnitude = q11EdgeS001G026082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082F03AtanMagnitude q11EdgeS001G026082F03AtanReduced q11EdgeS001G026082F03AtanShifted q11EdgeS001G026082F03AtanPositive
    q11EdgeS001G026082F03AtanReduced_exact q11EdgeS001G026082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03AtanMagnitude = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (1 : Int) * 194837539550000000000 < (9858549378330687145327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9663711838780687145326 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082F03AtanShifted.lo = N3.frac (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1362a2c042646ae
  have hBridge24 : q11EdgeS001G026082F03AtanShifted.hi = N3.frac (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3a594e13730bd371
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3055254716461217459072119562088478911666346156982297355724928793379241843987268812019268764637057422662318418650395560519741948821597788616232406208885248300741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F03AtanShifted.hi) = N3.frac (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3055254716320598295621466500977972386802669622221021361905245553603390172335869199686366301962847877812783370544013463625701497661036619877341611440377885813051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F03AtanShifted.lo) = N3.frac (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082F03AtanPositive.lo = N3.frac (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f406c8d92e4dbe
  have hBridge46 : q11EdgeS001G026082F03AtanPositive.hi = N3.frac (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f3733cf63d40b0
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F03AtanShifted.hi) = q11EdgeS001G026082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F03AtanShifted.lo) = q11EdgeS001G026082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082F03AtanValue_exact : atanI q11EdgeS001G026082F03AtanArgument = q11EdgeS001G026082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082F03AtanArgument q11EdgeS001G026082F03AtanMagnitude q11EdgeS001G026082F03AtanPositive q11EdgeS001G026082F03AtanValue
    q11EdgeS001G026082F03AtanMagnitude_exact q11EdgeS001G026082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03AtanArgument = N3.frac (9858549378330687145327) (194837539550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (194837539550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 194837539549999999999 rfl
  have hInt7 : (0 : Int) * 194837539550000000000 ≤ (9858549378330687145327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9858549378330687145327 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F03AtanPositive.lo = N3.frac (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3f406c8d92e4dbe
  have hBridge10 : q11EdgeS001G026082F03AtanPositive.hi = N3.frac (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99f3733cf63d40b0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705381668645 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1439006402109357380626582634124157599719246390071641403524063842078990195502876827973557623577046667786791333817558622604009099117928460091087642067676575680112748749737951232 rfl
  have hInt13 : (4574000236628736931407189101357219726792641129799509827955483696295765308507471244599112456083612697068455085302826929144349349011944630205531311833450244682335804594622561807 : Int) * 1099511627776 < ((1705381668645 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1509991196544276830068299963747826476512726429208555665321433351438816741678094478520780402599360387390442479912960245368194727304259690510656028437592262719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G026082F03AtanPositive.lo) = N3.frac (1705381668645) 1099511627776 := root129_rdn_cert (1705381668645 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705381668647 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1439006418356648604087772317657319812061272527323648326815422276673826037817634081208432240885255881117492885567801950513492931792756697350570752479559411385878453218101428223 rfl
  have hInt17 : (4574000236631419029113482495209681824177896482554061322315443060662549206900469627713554031027433232480655761184029057515901267652598894786536335687555725888066881650762187249 : Int) * 1099511627776 ≤ (1705381668647 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1509991180296985606607110280214664264170700291956548742030074916843980899363337225285905785291151174059740928162716917458710894629431453251172918025709427014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G026082F03AtanPositive.hi) = N3.frac (1705381668647) 1099511627776 := root129_rup_cert (1705381668647 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082F03AtanValue.lo = N3.frac (1705381668645) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082F03AtanValue.hi = N3.frac (1705381668647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705381668645 : Int) * 1099511627776 = (1705381668645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082F03AtanPositive.lo) = q11EdgeS001G026082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705381668647 : Int) * 1099511627776 = (1705381668647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082F03AtanPositive.hi) = q11EdgeS001G026082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082F03 : EV := ⟨⟨((326677567359 : Rat) / 68719476736), ((5226841077751 : Rat) / 1099511627776)⟩, ⟨((1951749735425 : Rat) / 1099511627776), ((975874867713 : Rat) / 549755813888)⟩, ⟨((1705381668645 : Rat) / 1099511627776), ((1705381668647 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082F03AtU_exact : edge q11EdgeS001G026082F03U q11EdgeS001G026082Y = q11EdgeS001G026082F03 := by
  refine q11Edge082_exact q11EdgeS001G026082F03U q11EdgeS001G026082Y q11EdgeS001G026082F03LogArgument q11EdgeS001G026082F03AtanArgument q11EdgeS001G026082F03LogValue q11EdgeS001G026082F03AtanValue q11EdgeS001G026082F03
    q11EdgeS001G026082F03LogArgument_exact q11EdgeS001G026082F03AtanArgument_exact q11EdgeS001G026082F03LogValue_exact q11EdgeS001G026082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F03U = N3.frac (29575648134992061435981) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (29575648134992061435981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29575648134992061435981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082F03LogValue.lo = N3.frac (1951749735425) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G026082F03LogValue.hi = N3.frac (975874867713) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1951749735425 : Int) * (1099511627776 : Int) = (1951749735425 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) = N3.frac (1951749735425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (975874867713 : Int) * (549755813888 : Int) = (975874867713 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) = N3.frac (975874867713) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082F03AtanValue.lo = N3.frac (1705381668645) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082F03AtanValue.hi = N3.frac (1705381668647) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1951749735425 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852238107649 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) - (1 : Rat)) = N3.frac (852238107649) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29575648134992061435981 : Int) * (852238107649 : Int) * (5511884854491232925641311518720000 : Int) = (25205494399058310537837996999918669 : Int) * 5013030071942223845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) - (1 : Rat))) = N3.frac (25205494399058310537837996999918669) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1705381668645 : Int) * (8612320085142551446314549248 : Int) = (1557526726464680542545703125 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.lo) = N3.frac (1557526726464680542545703125) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5511884854491232925641311518720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25205494399058310537837996999918669 : Int) * 8612320085142551446314549248 + (1557526726464680542545703125 : Int) * 5511884854491232925641311518720000) * (5511884854491232925641311518720000 : Int) = (26202311503995706085067246999918669 : Int) * 5511884854491232925641311518720000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.lo)) = N3.frac (26202311503995706085067246999918669) (5511884854491232925641311518720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((975874867713 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (426119053825 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) - (1 : Rat)) = N3.frac (426119053825) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110237697089824658512826230374400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29575648134992061435981 : Int) * (426119053825 : Int) * (110237697089824658512826230374400 : Int) = (504109887981757723719459781227093 : Int) * 5013030071942223845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) - (1 : Rat))) = N3.frac (504109887981757723719459781227093) (110237697089824658512826230374400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1705381668647 : Int) * (8612320085142551446314549248 : Int) = (1557526726466507144478984375 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.hi) = N3.frac (1557526726466507144478984375) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110237697089824658512826230374400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110237697089824658512826230374400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((504109887981757723719459781227093 : Int) * 8612320085142551446314549248 + (1557526726466507144478984375 : Int) * 110237697089824658512826230374400) * (110237697089824658512826230374400 : Int) = (524046230080529015168790781227093 : Int) * 110237697089824658512826230374400 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.hi)) = N3.frac (524046230080529015168790781227093) (110237697089824658512826230374400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5511884854491232925641311518720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5226841077744 : Int) * 5511884854491232925641311518720000 ≤ (26202311503995706085067246999918669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2343001848386164427542060433670144 rfl
  have hInt80 : (26202311503995706085067246999918669 : Int) * 1099511627776 < ((5226841077744 : Int)+1) * 5511884854491232925641311518720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3168883006105068498099251085049855 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.lo))) = N3.frac (5226841077744) 1099511627776 := root129_rdn_cert (5226841077744 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110237697089824658512826230374400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5226841077751 : Int)-1) * 110237697089824658512826230374400 < (524046230080529015168790781227093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61516371728981091985045132935167 rfl
  have hInt84 : (524046230080529015168790781227093 : Int) * 1099511627776 ≤ (5226841077751 : Int) * 110237697089824658512826230374400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48721325360843566527781097439232 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.hi))) = N3.frac (5226841077751) 1099511627776 := root129_rup_cert (5226841077751 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082F03.g.lo = N3.frac (326677567359) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5226841077744 : Int) * 68719476736 = (326677567359 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.lo))) = q11EdgeS001G026082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082F03.g.hi = N3.frac (5226841077751) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5226841077751 : Int) * 1099511627776 = (5226841077751 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F03AtanValue.hi))) = q11EdgeS001G026082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082F03.l.lo = N3.frac (1951749735425) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1951749735425 : Int) * 1099511627776 = (1951749735425 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.lo) = q11EdgeS001G026082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082F03.l.hi = N3.frac (975874867713) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (975874867713 : Int) * 549755813888 = (975874867713 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F03LogValue.hi) = q11EdgeS001G026082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082F03.a.lo = N3.frac (1705381668645) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705381668645 : Int) * 1099511627776 = (1705381668645 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082F03AtanValue.lo = q11EdgeS001G026082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082F03.a.hi = N3.frac (1705381668647) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705381668647 : Int) * 1099511627776 = (1705381668647 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082F03AtanValue.hi = q11EdgeS001G026082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082F03_exact : edge (q11EdgeS001G026082X + frequencyEdge 3) q11EdgeS001G026082Y = q11EdgeS001G026082F03 := by
  rw [q11EdgeS001G026082F03U_exact]
  exact q11EdgeS001G026082F03AtU_exact

end Li2Lean.P0.Q11Data
end
