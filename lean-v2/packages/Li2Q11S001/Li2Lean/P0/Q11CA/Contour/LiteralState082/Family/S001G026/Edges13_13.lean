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
def q11EdgeS001G026082F04U : Rat := ((34588678206934285280981 : Rat) / 5013030071942223845000)
def q11EdgeS001G026082F04LogArgument : Rat := ((1196718315104211844637603590986429746120322361 : Rat) / 25130470502197057979084271764086584025000000)
def q11EdgeS001G026082F04AtanArgument : Rat := ((34588678206934285280981 : Rat) / 584512618650000000000)
theorem q11EdgeS001G026082F04U_exact : q11EdgeS001G026082X + frequencyEdge 4 = q11EdgeS001G026082F04U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 2 + (9 : Int) * 5013030071942223845000) * (5013030071942223845000 : Int) = (34588678206934285280981 : Int) * 5013030071942223845000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G026082X + frequencyEdge 4) = N3.frac (34588678206934285280981) (5013030071942223845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082F04U = N3.frac (34588678206934285280981) (5013030071942223845000) := rfl
  have hInt9 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34588678206934285280981 : Int) * 5013030071942223845000 = (34588678206934285280981 : Int) * 5013030071942223845000 := rfl
  have hBridge12 : (q11EdgeS001G026082X + frequencyEdge 4) = q11EdgeS001G026082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082F04LogArgument_exact : q11EdgeS001G026082F04U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082F04LogArgument := by
  have hBridge1 : q11EdgeS001G026082F04U = N3.frac (34588678206934285280981) (5013030071942223845000) := rfl
  have hInt2 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34588678206934285280981 : Int) * (34588678206934285280981 : Int) * (25130470502197057979084271764086584025000000 : Int) = (1196376660102850764309781090986429746120322361 : Int) * 5013030071942223845000 * 5013030071942223845000 := rfl
  have hBridge6 : (q11EdgeS001G026082F04U * q11EdgeS001G026082F04U) = N3.frac (1196376660102850764309781090986429746120322361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04U ^ 2) = (q11EdgeS001G026082F04U * q11EdgeS001G026082F04U) := pow_two q11EdgeS001G026082F04U
  have hBridge8 : (q11EdgeS001G026082F04U ^ 2) = N3.frac (1196376660102850764309781090986429746120322361) (25130470502197057979084271764086584025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1196376660102850764309781090986429746120322361 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 25130470502197057979084271764086584025000000) * (25130470502197057979084271764086584025000000 : Int) = (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082F04U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082F04LogArgument = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := rfl
  have hInt23 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 = (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 := rfl
  have hBridge26 : ((q11EdgeS001G026082F04U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082F04AtanArgument_exact : q11EdgeS001G026082F04U / q11EdgeS001G026082Y = q11EdgeS001G026082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G026082F04U = N3.frac (34588678206934285280981) (5013030071942223845000) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34588678206934285280981 : Int) * 1002606014388444769 * (584512618650000000000 : Int) = (34588678206934285280981 : Int) * 5013030071942223845000 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082F04U / q11EdgeS001G026082Y) = N3.frac (34588678206934285280981) (584512618650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082F04AtanArgument = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hInt10 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34588678206934285280981 : Int) * 584512618650000000000 = (34588678206934285280981 : Int) * 584512618650000000000 := rfl
  have hBridge13 : (q11EdgeS001G026082F04U / q11EdgeS001G026082Y) = q11EdgeS001G026082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082F04LogK : Int := 6
def q11EdgeS001G026082F04LogDown : Rat := ((818109000457 : Rat) / 1099511627776)
def q11EdgeS001G026082F04LogUp : Rat := ((409054500229 : Rat) / 549755813888)
def q11EdgeS001G026082F04LogY : Rat := ((-281402627319 : Rat) / 1917620628233)
theorem q11EdgeS001G026082F04LogK_exact : logRed q11EdgeS001G026082F04LogArgument = q11EdgeS001G026082F04LogK := by
  have hBridge1 : q11EdgeS001G026082F04LogArgument = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := rfl
  have hInt2 : (25130470502197057979084271764086584025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5870497725057346087269601167272791782048759 : Int) * 1196718315104211844637603590986429746120322361 + (279554342038265411188197883082337596492322484 : Int) * 25130470502197057979084271764086584025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082F04LogArgument.num = (1196718315104211844637603590986429746120322361 : Int) ∧ q11EdgeS001G026082F04LogArgument.den = (25130470502197057979084271764086584025000000 : Nat) := N3.canonical hInt2 (-5870497725057346087269601167272791782048759) (279554342038265411188197883082337596492322484) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1196718315104211844637603590986429746120322361 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1196718315104211844637603590986429746120322361 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1196718315104211844637603590986429746120322361 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1196718315104211844637603590986429746120322361 : Int) * 1 * (804175056070305855330696696450770688800000000 : Int) = (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082F04LogArgument / pow2z (5 : Int)) = N3.frac (1196718315104211844637603590986429746120322361) (804175056070305855330696696450770688800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (804175056070305855330696696450770688800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 804175056070305855330696696450770688799999999 rfl
  have hInt41 : (4 : Int) * 804175056070305855330696696450770688800000000 < (1196718315104211844637603590986429746120322361 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 373454721031412112590023987156206483160967082 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G026082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1196718315104211844637603590986429746120322361 : Int) - (Nat.log2 25130470502197057979084271764086584025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G026082F04LogDown_exact : rdn (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK) = q11EdgeS001G026082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogArgument = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608350112140611710661393392901541377600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196718315104211844637603590986429746120322361 : Int) * 1 * (1608350112140611710661393392901541377600000000 : Int) = (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK) = N3.frac (1196718315104211844637603590986429746120322361) (1608350112140611710661393392901541377600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608350112140611710661393392901541377600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818109000457 : Int) * 1608350112140611710661393392901541377600000000 ≤ (1196718315104211844637603590986429746120322361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324345125289702099768396240459250333761499136 rfl
  have hInt18 : (1196718315104211844637603590986429746120322361 : Int) * 1099511627776 < ((818109000457 : Int)+1) * 1608350112140611710661393392901541377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284004986850909610892997152442291043838500863 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK)) = N3.frac (818109000457) 1099511627776 := root129_rdn_cert (818109000457 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F04LogDown = N3.frac (818109000457) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818109000457 : Int) * 1099511627776 = (818109000457 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK)) = q11EdgeS001G026082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F04LogUp_exact : rup (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK) = q11EdgeS001G026082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G026082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G026082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogArgument = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := rfl
  have hInt10 : (25130470502197057979084271764086584025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1608350112140611710661393392901541377600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1196718315104211844637603590986429746120322361 : Int) * 1 * (1608350112140611710661393392901541377600000000 : Int) = (1196718315104211844637603590986429746120322361 : Int) * 25130470502197057979084271764086584025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK) = N3.frac (1196718315104211844637603590986429746120322361) (1608350112140611710661393392901541377600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1608350112140611710661393392901541377600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818109000458 : Int)-1) * 1608350112140611710661393392901541377600000000 < (1196718315104211844637603590986429746120322361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324345125289702099768396240459250333761499135 rfl
  have hInt18 : (1196718315104211844637603590986429746120322361 : Int) * 1099511627776 ≤ (818109000458 : Int) * 1608350112140611710661393392901541377600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284004986850909610892997152442291043838500864 rfl
  have hBridge19 : (rup (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK)) = N3.frac (818109000458) 1099511627776 := root129_rup_cert (818109000458 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082F04LogUp = N3.frac (409054500229) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818109000458 : Int) * 549755813888 = (409054500229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082F04LogArgument / pow2z q11EdgeS001G026082F04LogK)) = q11EdgeS001G026082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082F04LogY_exact : logCoordinate q11EdgeS001G026082F04LogDown = q11EdgeS001G026082F04LogY := by
  have hBridge1 : q11EdgeS001G026082F04LogDown = N3.frac (818109000457) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818109000457 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281402627319 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082F04LogDown - (1 : Rat)) = N3.frac (-281402627319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818109000457 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917620628233 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082F04LogDown + (1 : Rat)) = N3.frac (1917620628233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281402627319 : Int) * 1099511627776 * (1917620628233 : Int) = (-281402627319 : Int) * 1099511627776 * (1917620628233 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082F04LogDown - (1 : Rat)) / (q11EdgeS001G026082F04LogDown + (1 : Rat))) = N3.frac (-281402627319) (1917620628233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082F04LogDown = ((q11EdgeS001G026082F04LogDown - (1 : Rat)) / (q11EdgeS001G026082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082F04LogDown = N3.frac (-281402627319) (1917620628233) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt23 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281402627319 : Int) * 1917620628233 = (-281402627319 : Int) * 1917620628233 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082F04LogDown = q11EdgeS001G026082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082F04LogH0 : Rat := ((23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828 : Rat) / 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715)
def q11EdgeS001G026082F04LogH1 : Rat := ((6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099 : Rat) / 19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305)
def q11EdgeS001G026082F04LogH2 : Rat := ((353521331586367603060822165123335360245628093030395146250867943267942315808 : Rat) / 1740380471136801547491439625075954875986278403849413985468439887923737724915)
def q11EdgeS001G026082F04LogH3 : Rat := ((13752780620287560903955249123624836965175179497765 : Rat) / 94656144592801159625036709194695784512701884876647)
def q11EdgeS001G026082F04LogH4 : Rat := ((3742058596366391419079548 : Rat) / 33095419864422530370320601)
def q11EdgeS001G026082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F04LogP1 : Rat := ((79187438662036005127761 : Rat) / 3677268873824725596702289)
def q11EdgeS001G026082F04LogP2 : Rat := ((6270650441853714657936184618160789085932873121 : Rat) / 13522306370400165660719529884956540644671697839521)
def q11EdgeS001G026082F04LogP3 : Rat := ((496556747235360002622475445058846807735590199530495591606591407812081 : Rat) / 49725156318194329928326846430741567885322240109983256727669711083535363569)
def q11EdgeS001G026082F04LogP4 : Rat := ((39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641 : Rat) / 182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441)
def q11EdgeS001G026082F04LogP5 : Rat := ((3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801 : Rat) / 672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449)
def q11EdgeS001G026082F04LogP6 : Rat := ((246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561 : Rat) / 2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761)
theorem q11EdgeS001G026082F04LogH6_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 6 0 = q11EdgeS001G026082F04LogH6 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082F04LogH5_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 5 1 = q11EdgeS001G026082F04LogH5 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3677268873824725596702289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH6)) = q11EdgeS001G026082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 5 0 q11EdgeS001G026082F04LogH6 q11EdgeS001G026082F04LogH5 q11EdgeS001G026082F04LogH6_exact hBridge32
theorem q11EdgeS001G026082F04LogH4_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 4 2 = q11EdgeS001G026082F04LogH4 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH4 = N3.frac (3742058596366391419079548) (33095419864422530370320601) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (1 : Int) * (3677268873824725596702289 : Int) = (7198858060185091375251 : Int) * 3677268873824725596702289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH5) = N3.frac (7198858060185091375251) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33095419864422530370320601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3677268873824725596702289 + (7198858060185091375251 : Int) * 9) * (33095419864422530370320601 : Int) = (3742058596366391419079548 : Int) * 9 * 3677268873824725596702289 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH5)) = N3.frac (3742058596366391419079548) (33095419864422530370320601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33095419864422530370320601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33095419864422530370320601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3742058596366391419079548 : Int) * 33095419864422530370320601 = (3742058596366391419079548 : Int) * 33095419864422530370320601 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH5)) = q11EdgeS001G026082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 4 1 q11EdgeS001G026082F04LogH5 q11EdgeS001G026082F04LogH4 q11EdgeS001G026082F04LogH5_exact hBridge32
theorem q11EdgeS001G026082F04LogH3_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 3 3 = q11EdgeS001G026082F04LogH3 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH3 = N3.frac (13752780620287560903955249123624836965175179497765) (94656144592801159625036709194695784512701884876647) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH4 = N3.frac (3742058596366391419079548) (33095419864422530370320601) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33095419864422530370320601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (3742058596366391419079548 : Int) * (13522306370400165660719529884956540644671697839521 : Int) = (32924892841056463319388462666899474357640236892 : Int) * 3677268873824725596702289 * 33095419864422530370320601 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH4) = N3.frac (32924892841056463319388462666899474357640236892) (13522306370400165660719529884956540644671697839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94656144592801159625036709194695784512701884876647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13522306370400165660719529884956540644671697839521 + (32924892841056463319388462666899474357640236892 : Int) * 7) * (94656144592801159625036709194695784512701884876647 : Int) = (13752780620287560903955249123624836965175179497765 : Int) * 7 * 13522306370400165660719529884956540644671697839521 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH4)) = N3.frac (13752780620287560903955249123624836965175179497765) (94656144592801159625036709194695784512701884876647) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94656144592801159625036709194695784512701884876647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94656144592801159625036709194695784512701884876647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13752780620287560903955249123624836965175179497765 : Int) * 94656144592801159625036709194695784512701884876647 = (13752780620287560903955249123624836965175179497765 : Int) * 94656144592801159625036709194695784512701884876647 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH4)) = q11EdgeS001G026082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 3 2 q11EdgeS001G026082F04LogH4 q11EdgeS001G026082F04LogH3 q11EdgeS001G026082F04LogH4_exact hBridge32
theorem q11EdgeS001G026082F04LogH2_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 2 4 = q11EdgeS001G026082F04LogH2 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH2 = N3.frac (353521331586367603060822165123335360245628093030395146250867943267942315808) (1740380471136801547491439625075954875986278403849413985468439887923737724915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH3 = N3.frac (13752780620287560903955249123624836965175179497765) (94656144592801159625036709194695784512701884876647) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94656144592801159625036709194695784512701884876647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (348076094227360309498287925015190975197255680769882797093687977584747544983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (13752780620287560903955249123624836965175179497765 : Int) * (348076094227360309498287925015190975197255680769882797093687977584747544983 : Int) = (1089047471801458712506848021628877009674482452102469831435993136638954165 : Int) * 3677268873824725596702289 * 94656144592801159625036709194695784512701884876647 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH3) = N3.frac (1089047471801458712506848021628877009674482452102469831435993136638954165) (348076094227360309498287925015190975197255680769882797093687977584747544983) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (348076094227360309498287925015190975197255680769882797093687977584747544983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1740380471136801547491439625075954875986278403849413985468439887923737724915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 348076094227360309498287925015190975197255680769882797093687977584747544983 + (1089047471801458712506848021628877009674482452102469831435993136638954165 : Int) * 5) * (1740380471136801547491439625075954875986278403849413985468439887923737724915 : Int) = (353521331586367603060822165123335360245628093030395146250867943267942315808 : Int) * 5 * 348076094227360309498287925015190975197255680769882797093687977584747544983 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH3)) = N3.frac (353521331586367603060822165123335360245628093030395146250867943267942315808) (1740380471136801547491439625075954875986278403849413985468439887923737724915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1740380471136801547491439625075954875986278403849413985468439887923737724915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1740380471136801547491439625075954875986278403849413985468439887923737724915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353521331586367603060822165123335360245628093030395146250867943267942315808 : Int) * 1740380471136801547491439625075954875986278403849413985468439887923737724915 = (353521331586367603060822165123335360245628093030395146250867943267942315808 : Int) * 1740380471136801547491439625075954875986278403849413985468439887923737724915 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH3)) = q11EdgeS001G026082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 2 3 q11EdgeS001G026082F04LogH3 q11EdgeS001G026082F04LogH2 q11EdgeS001G026082F04LogH3_exact hBridge32
theorem q11EdgeS001G026082F04LogH1_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 1 5 = q11EdgeS001G026082F04LogH1 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH1 = N3.frac (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099) (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH2 = N3.frac (353521331586367603060822165123335360245628093030395146250867943267942315808) (1740380471136801547491439625075954875986278403849413985468439887923737724915) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1740380471136801547491439625075954875986278403849413985468439887923737724915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (353521331586367603060822165123335360245628093030395146250867943267942315808 : Int) * (6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435 : Int) = (27994448760716776303472824666348270741015314198476538145194374692689354744454734531832245249945888 : Int) * 3677268873824725596702289 * 1740380471136801547491439625075954875986278403849413985468439887923737724915 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH2) = N3.frac (27994448760716776303472824666348270741015314198476538145194374692689354744454734531832245249945888) (6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435 + (27994448760716776303472824666348270741015314198476538145194374692689354744454734531832245249945888 : Int) * 3) * (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 : Int) = (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099 : Int) * 3 * 6399846935123771577915811681733392197891915822809430246392132441110764857844489048973281267432830435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH2)) = N3.frac (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099) (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099 : Int) * 19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 = (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099 : Int) * 19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH2)) = q11EdgeS001G026082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 1 4 q11EdgeS001G026082F04LogH2 q11EdgeS001G026082F04LogH1 q11EdgeS001G026082F04LogH2_exact hBridge32
theorem q11EdgeS001G026082F04LogH0_exact : hsum (q11EdgeS001G026082F04LogY ^ 2) 0 6 = q11EdgeS001G026082F04LogH0 := by
  have hBridge1 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt2 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge6 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge8 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082F04LogH0 = N3.frac (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828) (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082F04LogH1 = N3.frac (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099) (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305) := rfl
  have hInt19 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79187438662036005127761 : Int) * (6483830281405921906826230155732437010114961765404859860827715565188832922077853252568778003182668099 : Int) * (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) = (171145970901294363752675613450238110192346781895851215957887204985717590680846874093292399375756573041503627322508451332113 : Int) * 3677268873824725596702289 * 19199540805371314733747435045200176593675747468428290739176397323332294573533467146919843802298491305 := rfl
  have hBridge23 : ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH1) = N3.frac (171145970901294363752675613450238110192346781895851215957887204985717590680846874093292399375756573041503627322508451332113) (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 + (171145970901294363752675613450238110192346781895851215957887204985717590680846874093292399375756573041503627322508451332113 : Int) * 1) * (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) = (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828 : Int) * 1 * 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH1)) = N3.frac (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828) (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828 : Int) * 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 = (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828 : Int) * 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082F04LogY ^ 2) * q11EdgeS001G026082F04LogH1)) = q11EdgeS001G026082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 0 5 q11EdgeS001G026082F04LogH1 q11EdgeS001G026082F04LogH0 q11EdgeS001G026082F04LogH1_exact hBridge32
theorem q11EdgeS001G026082F04LogP0_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F04LogP0 := by
  have hBridge1 : q11EdgeS001G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082F04LogP1_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F04LogP1 := by
  have hBridge1 : q11EdgeS001G026082F04LogP1 = N3.frac (79187438662036005127761) (3677268873824725596702289) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79187438662036005127761 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP0 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79187438662036005127761 : Int) * 3677268873824725596702289 = (79187438662036005127761 : Int) * 3677268873824725596702289 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP0 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 0 q11EdgeS001G026082F04LogP0 q11EdgeS001G026082F04LogP1 q11EdgeS001G026082F04LogP0_exact hBridge19
theorem q11EdgeS001G026082F04LogP2_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F04LogP2 := by
  have hBridge1 : q11EdgeS001G026082F04LogP2 = N3.frac (6270650441853714657936184618160789085932873121) (13522306370400165660719529884956540644671697839521) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP1 = N3.frac (79187438662036005127761) (3677268873824725596702289) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79187438662036005127761 : Int) * (79187438662036005127761 : Int) * (13522306370400165660719529884956540644671697839521 : Int) = (6270650441853714657936184618160789085932873121 : Int) * 3677268873824725596702289 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP1 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (6270650441853714657936184618160789085932873121) (13522306370400165660719529884956540644671697839521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6270650441853714657936184618160789085932873121 : Int) * 13522306370400165660719529884956540644671697839521 = (6270650441853714657936184618160789085932873121 : Int) * 13522306370400165660719529884956540644671697839521 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP1 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 1 q11EdgeS001G026082F04LogP1 q11EdgeS001G026082F04LogP2 q11EdgeS001G026082F04LogP1_exact hBridge19
theorem q11EdgeS001G026082F04LogP3_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F04LogP3 := by
  have hBridge1 : q11EdgeS001G026082F04LogP3 = N3.frac (496556747235360002622475445058846807735590199530495591606591407812081) (49725156318194329928326846430741567885322240109983256727669711083535363569) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP2 = N3.frac (6270650441853714657936184618160789085932873121) (13522306370400165660719529884956540644671697839521) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (13522306370400165660719529884956540644671697839521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49725156318194329928326846430741567885322240109983256727669711083535363569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6270650441853714657936184618160789085932873121 : Int) * (79187438662036005127761 : Int) * (49725156318194329928326846430741567885322240109983256727669711083535363569 : Int) = (496556747235360002622475445058846807735590199530495591606591407812081 : Int) * 13522306370400165660719529884956540644671697839521 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP2 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (496556747235360002622475445058846807735590199530495591606591407812081) (49725156318194329928326846430741567885322240109983256727669711083535363569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49725156318194329928326846430741567885322240109983256727669711083535363569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49725156318194329928326846430741567885322240109983256727669711083535363569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (496556747235360002622475445058846807735590199530495591606591407812081 : Int) * 49725156318194329928326846430741567885322240109983256727669711083535363569 = (496556747235360002622475445058846807735590199530495591606591407812081 : Int) * 49725156318194329928326846430741567885322240109983256727669711083535363569 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP2 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 2 q11EdgeS001G026082F04LogP2 q11EdgeS001G026082F04LogP3 q11EdgeS001G026082F04LogP2_exact hBridge19
theorem q11EdgeS001G026082F04LogP4_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F04LogP4 := by
  have hBridge1 : q11EdgeS001G026082F04LogP4 = N3.frac (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641) (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP3 = N3.frac (496556747235360002622475445058846807735590199530495591606591407812081) (49725156318194329928326846430741567885322240109983256727669711083535363569) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (49725156318194329928326846430741567885322240109983256727669711083535363569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (496556747235360002622475445058846807735590199530495591606591407812081 : Int) * (79187438662036005127761 : Int) * (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 : Int) = (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641 : Int) * 49725156318194329928326846430741567885322240109983256727669711083535363569 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP3 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641) (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641 : Int) * 182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 = (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641 : Int) * 182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP3 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 3 q11EdgeS001G026082F04LogP3 q11EdgeS001G026082F04LogP4 q11EdgeS001G026082F04LogP3_exact hBridge19
theorem q11EdgeS001G026082F04LogP5_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F04LogP5 := by
  have hBridge1 : q11EdgeS001G026082F04LogP5 = N3.frac (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801) (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP4 = N3.frac (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641) (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39321056963920186874280229168629834091465985155165307787049194117006834412963620829884280641 : Int) * (79187438662036005127761 : Int) * (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 : Int) = (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801 : Int) * 182852769574964902226166048049525491368340452080269435611203784031736138795556829970665179069509441 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP4 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801) (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801 : Int) * 672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 = (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801 : Int) * 672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP4 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 4 q11EdgeS001G026082F04LogP4 q11EdgeS001G026082F04LogP5 q11EdgeS001G026082F04LogP4_exact hBridge19
theorem q11EdgeS001G026082F04LogP6_exact : (q11EdgeS001G026082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F04LogP6 := by
  have hBridge1 : q11EdgeS001G026082F04LogP6 = N3.frac (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561) (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761) := rfl
  have hBridge2 : q11EdgeS001G026082F04LogP5 = N3.frac (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801) (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449) := rfl
  have hBridge3 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hInt4 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge8 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge10 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge9.trans hBridge8
  have hInt11 : (672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3113733786456853504850326657785993696597332073123834829012606473432957545526722422759835936419806686713324783974801 : Int) * (79187438662036005127761 : Int) * (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 : Int) = (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561 : Int) * 672398798050663234520147898981531498820949998206123535706747502955751754071094405820448836025298483656746370099898551810449 * 3677268873824725596702289 := rfl
  have hBridge15 : (q11EdgeS001G026082F04LogP5 * (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561) (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561 : Int) * 2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 = (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561 : Int) * 2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 := rfl
  have hBridge19 : (q11EdgeS001G026082F04LogP5 * (q11EdgeS001G026082F04LogY ^ 2)) = q11EdgeS001G026082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04LogY ^ 2) 5 q11EdgeS001G026082F04LogP5 q11EdgeS001G026082F04LogP6 q11EdgeS001G026082F04LogP5_exact hBridge19
def q11EdgeS001G026082F04LogPositive : QI := ⟨((4247696298249 : Rat) / 1099511627776), ((4247696298317 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F04LogPositive_exact : logPos q11EdgeS001G026082F04LogArgument q11EdgeS001G026082F04LogK = q11EdgeS001G026082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082F04LogArgument q11EdgeS001G026082F04LogK q11EdgeS001G026082F04LogDown q11EdgeS001G026082F04LogUp q11EdgeS001G026082F04LogY q11EdgeS001G026082F04LogH0 q11EdgeS001G026082F04LogP6 q11EdgeS001G026082F04LogPositive
    q11EdgeS001G026082F04LogDown_exact q11EdgeS001G026082F04LogUp_exact q11EdgeS001G026082F04LogY_exact q11EdgeS001G026082F04LogH0_exact q11EdgeS001G026082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04LogDown = N3.frac (818109000457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082F04LogUp = N3.frac (409054500229) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G026082F04LogY = N3.frac (-281402627319) (1917620628233) := rfl
  have hBridge7 : q11EdgeS001G026082F04LogH0 = N3.frac (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828) (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715) := rfl
  have hBridge8 : q11EdgeS001G026082F04LogP6 = N3.frac (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561) (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818109000457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818109000456 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917620628233 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917620628232 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281402627319 : Int) * 1 < (0 : Int) * 1917620628233 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281402627318 rfl
  have hBridge16 : q11EdgeS001G026082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082F04LogY) = N3.frac (281402627319) (1917620628233) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281402627319) (1917620628233))
  have hInt18 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281402627319 : Int) * (23705103902674507571957852077803840568925596719110174965694049808437028983169151077809001660261203501027626580818957764697828 : Int) * (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) = (-6670678519082486901633499023425963939604262625787449691172086308419428608830350144286293665265935700994095236245295405669264187332763132 : Int) * 1917620628233 * 23533957931773213208205176464353602458733249937214323749736162603451311392488304203715709260885446927986122953496449313365715 := rfl
  have hBridge22 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0) = N3.frac (-6670678519082486901633499023425963939604262625787449691172086308419428608830350144286293665265935700994095236245295405669264187332763132) (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6670678519082486901633499023425963939604262625787449691172086308419428608830350144286293665265935700994095236245295405669264187332763132 : Int) * (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) = (-13341357038164973803266998046851927879208525251574899382344172616838857217660700288572587330531871401988190472490590811338528374665526264 : Int) * 1 * 45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) = N3.frac (-13341357038164973803266998046851927879208525251574899382344172616838857217660700288572587330531871401988190472490590811338528374665526264) (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4741491834444915217474337671003797165991403685971315354251844457226975181664795725095158457198847344488149197376836848864073360050669173160817506207615067246313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281402627319 : Int) * (246568603224961203607650083006048037216516040481781296864919599807109318691202973622889319587297825233119050921774990101184362435409550561 : Int) * (4741491834444915217474337671003797165991403685971315354251844457226975181664795725095158457198847344488149197376836848864073360050669173160817506207615067246313 : Int) = (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 1917620628233 * 2472591170868861489250674114050253164786927134878505975179336965815216328925436611675587235432281508932760398839172101320630068046474084605012417761 := rfl
  have hBridge32 : ((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) = N3.frac (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959) (4741491834444915217474337671003797165991403685971315354251844457226975181664795725095158457198847344488149197376836848864073360050669173160817506207615067246313) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917620628233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281402627319 : Int) * (-281402627319 : Int) * (3677268873824725596702289 : Int) = (79187438662036005127761 : Int) * 1917620628233 * 1917620628233 := rfl
  have hBridge37 : (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) = N3.frac (79187438662036005127761) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082F04LogY ^ 2) = (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogY) := pow_two q11EdgeS001G026082F04LogY
  have hBridge39 : (q11EdgeS001G026082F04LogY ^ 2) = N3.frac (79187438662036005127761) (3677268873824725596702289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3677268873824725596702289 - (79187438662036005127761 : Int) * 1) * (3677268873824725596702289 : Int) = (3598081435162689591574528 : Int) * 1 * 3677268873824725596702289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2)) = N3.frac (3598081435162689591574528) (3677268873824725596702289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4741491834444915217474337671003797165991403685971315354251844457226975181664795725095158457198847344488149197376836848864073360050669173160817506207615067246313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3677268873824725596702289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4639387091308162022704284285706994727053719835935808068516036789882291412804089687223143041973823784844528321678659506020308160663366129711696118455911135051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598081435162689591574528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 3677268873824725596702289 * (4639387091308162022704284285706994727053719835935808068516036789882291412804089687223143041973823784844528321678659506020308160663366129711696118455911135051776 : Int) = (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 4741491834444915217474337671003797165991403685971315354251844457226975181664795725095158457198847344488149197376836848864073360050669173160817506207615067246313 * (3598081435162689591574528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))) = N3.frac (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959) (4639387091308162022704284285706994727053719835935808068516036789882291412804089687223143041973823784844528321678659506020308160663366129711696118455911135051776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4639387091308162022704284285706994727053719835935808068516036789882291412804089687223143041973823784844528321678659506020308160663366129711696118455911135051776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * (2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 : Int) = (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 1 * 4639387091308162022704284285706994727053719835935808068516036789882291412804089687223143041973823784844528321678659506020308160663366129711696118455911135051776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2)))) = N3.frac (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959) (2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G026082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G026082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G026082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409054500229 : Int) * 1099511627776 - (818109000457 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818109000457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818109000457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818109000457 : Int) = (1 : Int) * 1099511627776 * (818109000457 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) / q11EdgeS001G026082F04LogDown) = N3.frac (1) (818109000457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13341357038164973803266998046851927879208525251574899382344172616838857217660700288572587330531871401988190472490590811338528374665526264 : Int) * 2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 - (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595) * (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) = (-3428806363125388023551210850882418340272025900878684011333782694254703823153312042062333055448972422904061687787540352776768191330581906677199463380377101694323 : Int) * 45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 * 2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) = N3.frac (-3428806363125388023551210850882418340272025900878684011333782694254703823153312042062333055448972422904061687787540352776768191330581906677199463380377101694323) (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3428806363125388023551210850882418340272025900878684011333782694254703823153312042062333055448972422904061687787540352776768191330581906677199463380377101694323 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440) * (1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000 : Int) = (4273210989462993892381106831929219515942222422273166232974231763946514024043576626558107617520371929525743689110655487415545154786715787382652915159429155633148002406457500413 : Int) * 11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogK : Rat) * L2.lo)) = N3.frac (4273210989462993892381106831929219515942222422273166232974231763946514024043576626558107617520371929525743689110655487415545154786715787382652915159429155633148002406457500413) (1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13341357038164973803266998046851927879208525251574899382344172616838857217660700288572587330531871401988190472490590811338528374665526264 : Int) * 2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 + (69385052761880139097037234605510351039850705451280219490943473229418607894352591230186510447809856800334594582499230961418497242922176965650370375959 : Int) * 45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595) * (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) = (-3428806362431537495932409459912045994216922390480176956820980499345269090859125963118807143147107318425963119784194406951775881716396934247977693723873397934733 : Int) * 45129203193935942463999463921936380877172788201966739314935312399628944606491131944234133205790326831891729007589842576231203881983231595 * 2319693545654081011352142142853497363526859917967904034258018394941145706402044843611571520986911892422264160839329753010154080331683064855848059227955567525888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) = N3.frac (-3428806362431537495932409459912045994216922390480176956820980499345269090859125963118807143147107318425963119784194406951775881716396934247977693723873397934733) (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818109000457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3428806362431537495932409459912045994216922390480176956820980499345269090859125963118807143147107318425963119784194406951775881716396934247977693723873397934733 : Int) * 818109000457 + (1 : Int) * 11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440) * (1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920 : Int) = (-489829480345337189881609581362501887710335865777487541950884686119170050512746194833189265336945385756412734032701718377987322495421784062053812851567414285259 : Int) * 11598467728270405056760710714267486817634299589839520171290091974705728532010224218057857604934559462111320804196648765050770401658415324279240296139777837629440 * 818109000457 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) / q11EdgeS001G026082F04LogDown)) = N3.frac (-489829480345337189881609581362501887710335865777487541950884686119170050512746194833189265336945385756412734032701718377987322495421784062053812851567414285259) (1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-489829480345337189881609581362501887710335865777487541950884686119170050512746194833189265336945385756412734032701718377987322495421784062053812851567414285259 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920) * (158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000 : Int) = (610458712790073810733027449494561609378904033269840672324797441619864184288937749559895448695221372763243836548903091493687651783318686424509512049695308639186088555068621861 : Int) * 1656923961181486436680101530609640973947757084262788595898584567815104076001460602579693943562079923158760114885235537864395771665487903468462899448539691089920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) / q11EdgeS001G026082F04LogDown)) + ((q11EdgeS001G026082F04LogK : Rat) * L2.hi)) = N3.frac (610458712790073810733027449494561609378904033269840672324797441619864184288937749559895448695221372763243836548903091493687651783318686424509512049695308639186088555068621861) (158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247696298249 : Int) * 1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000 ≤ (4273210989462993892381106831929219515942222422273166232974231763946514024043576626558107617520371929525743689110655487415545154786715787382652915159429155633148002406457500413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 686112234303831246203857295307341730026717646601337614713090305373531052179635026650162976285314180114124783639267716919165643204144486547902868386270173046851452861822271488 rfl
  have hInt115 : (4273210989462993892381106831929219515942222422273166232974231763946514024043576626558107617520371929525743689110655487415545154786715787382652915159429155633148002406457500413 : Int) * 1099511627776 < ((4247696298249 : Int)+1) * 1106116078211822992015906402041195565951757391914321915749558637114117482377073690229211578839736887179500656528153301720692672887650997569965390790918144000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 420003843907991745812049106733853835925039745312984301036468331740586430197438663579048602554422707065375872888885584801527029683506511022062522404647970953148547138177728511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogK : Rat) * L2.lo))) = N3.frac (4247696298249) 1099511627776 := root129_rdn_cert (4247696298249 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247696298317 : Int)-1) * 158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000 < (610458712790073810733027449494561609378904033269840672324797441619864184288937749559895448695221372763243836548903091493687651783318686424509512049695308639186088555068621861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116917109660458395124710440243824965506224539637720150591090518109921772681146544868694039613007989893931790023206389139370021621038124325209895307776614957984237769128411135 rfl
  have hInt119 : (610458712790073810733027449494561609378904033269840672324797441619864184288937749559895448695221372763243836548903091493687651783318686424509512049695308639186088555068621861 : Int) * 1099511627776 ≤ (4247696298317 : Int) * 158016582601688998859415200291599366564536770273474559392794091016302497482439098604173082691390983882785808075450471674384667555378713938566484398702592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41099472941230603734704760047774401058312230635754408801703572906380724801292553735479043078382993988854018052244082535014645934340589613356589090925977042015762230871588864 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) / q11EdgeS001G026082F04LogDown)) + ((q11EdgeS001G026082F04LogK : Rat) * L2.hi))) = N3.frac (4247696298317) 1099511627776 := root129_rup_cert (4247696298317 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082F04LogPositive.lo = N3.frac (4247696298249) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082F04LogPositive.hi = N3.frac (4247696298317) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247696298249 : Int) * 1099511627776 = (4247696298249 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogK : Rat) * L2.lo))) = q11EdgeS001G026082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247696298317 : Int) * 1099511627776 = (4247696298317 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082F04LogY * q11EdgeS001G026082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082F04LogY) * q11EdgeS001G026082F04LogP6) / ((1 : Rat) - (q11EdgeS001G026082F04LogY ^ 2))))) + ((q11EdgeS001G026082F04LogUp - q11EdgeS001G026082F04LogDown) / q11EdgeS001G026082F04LogDown)) + ((q11EdgeS001G026082F04LogK : Rat) * L2.hi))) = q11EdgeS001G026082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082F04LogValue : QI := ⟨((4247696298249 : Rat) / 1099511627776), ((4247696298317 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082F04LogValue_exact : logI q11EdgeS001G026082F04LogArgument = q11EdgeS001G026082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082F04LogArgument q11EdgeS001G026082F04LogK q11EdgeS001G026082F04LogPositive q11EdgeS001G026082F04LogValue q11EdgeS001G026082F04LogK_exact q11EdgeS001G026082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04LogArgument = N3.frac (1196718315104211844637603590986429746120322361) (25130470502197057979084271764086584025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25130470502197057979084271764086584025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25130470502197057979084271764086584024999999 rfl
  have hInt7 : (0 : Int) * 25130470502197057979084271764086584025000000 < (1196718315104211844637603590986429746120322361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1196718315104211844637603590986429746120322360 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F04LogPositive.lo = N3.frac (4247696298249) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082F04LogPositive.hi = N3.frac (4247696298317) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082F04LogValue.lo = N3.frac (4247696298249) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082F04LogValue.hi = N3.frac (4247696298317) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247696298249 : Int) * 1099511627776 = (4247696298249 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082F04LogPositive.lo = q11EdgeS001G026082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247696298317 : Int) * 1099511627776 = (4247696298317 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082F04LogPositive.hi = q11EdgeS001G026082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082F04AtanMagnitude : Rat := ((34588678206934285280981 : Rat) / 584512618650000000000)
def q11EdgeS001G026082F04AtanReduced : Rat := ((584512618650000000000 : Rat) / 34588678206934285280981)
def q11EdgeS001G026082F04AtanRatio : Rat := ((584512618650000000000 : Rat) / 34588678206934285280981)
def q11EdgeS001G026082F04AtanDown : Rat := ((9290300383 : Rat) / 549755813888)
def q11EdgeS001G026082F04AtanUp : Rat := ((18580600767 : Rat) / 1099511627776)
def q11EdgeS001G026082F04AtanIndex : Nat := 0
theorem q11EdgeS001G026082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082F04AtanArgument = q11EdgeS001G026082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082F04AtanArgument = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (0 : Int) * 584512618650000000000 ≤ (34588678206934285280981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34588678206934285280981 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082F04AtanMagnitude = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34588678206934285280981 : Int) * 584512618650000000000 = (34588678206934285280981 : Int) * 584512618650000000000 := rfl
  have hBridge11 : q11EdgeS001G026082F04AtanArgument = q11EdgeS001G026082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082F04AtanMagnitude = q11EdgeS001G026082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G026082F04AtanMagnitude = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt5 : (1 : Int) * 584512618650000000000 < (34588678206934285280981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34004165588284285280980 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (584512618650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 584512618650000000000 * (34588678206934285280981 : Int) = (584512618650000000000 : Int) * 1 * (34588678206934285280981 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082F04AtanMagnitude) = N3.frac (584512618650000000000) (34588678206934285280981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082F04AtanReduced = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hInt14 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (584512618650000000000 : Int) * 34588678206934285280981 = (584512618650000000000 : Int) * 34588678206934285280981 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082F04AtanMagnitude) = q11EdgeS001G026082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082F04AtanIndex_exact : atIdx q11EdgeS001G026082F04AtanReduced = q11EdgeS001G026082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G026082F04AtanReduced = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34588678206934285280981 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34588678206934285280980 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (584512618650000000000 : Int) * 8 < (1 : Int) * 34588678206934285280981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29912577257734285280980 rfl
  have hBridge13 : q11EdgeS001G026082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082F04AtanIndex]
theorem q11EdgeS001G026082F04AtanRatio_exact : (q11EdgeS001G026082F04AtanReduced - (q11EdgeS001G026082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082F04AtanReduced * ((q11EdgeS001G026082F04AtanIndex : Rat) / 4)) = q11EdgeS001G026082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G026082F04AtanReduced = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((584512618650000000000 : Int) * 1 - (0 : Int) * 34588678206934285280981) * (34588678206934285280981 : Int) = (584512618650000000000 : Int) * 34588678206934285280981 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082F04AtanReduced - ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (584512618650000000000) (34588678206934285280981) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (584512618650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34588678206934285280981 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082F04AtanReduced * ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082F04AtanReduced * ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (584512618650000000000 : Int) * 1 * (34588678206934285280981 : Int) = (584512618650000000000 : Int) * 34588678206934285280981 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F04AtanReduced - ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F04AtanReduced * ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (584512618650000000000) (34588678206934285280981) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082F04AtanRatio = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hInt35 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34588678206934285280981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (584512618650000000000 : Int) * 34588678206934285280981 = (584512618650000000000 : Int) * 34588678206934285280981 := rfl
  have hBridge38 : ((q11EdgeS001G026082F04AtanReduced - ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082F04AtanReduced * ((q11EdgeS001G026082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082F04AtanDown_exact : rdn q11EdgeS001G026082F04AtanRatio = q11EdgeS001G026082F04AtanDown := by
  have hBridge1 : q11EdgeS001G026082F04AtanRatio = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hInt2 : 0 < (34588678206934285280981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18580600766 : Int) * 34588678206934285280981 ≤ (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 783148018941906168554 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 < ((18580600766 : Int)+1) * 34588678206934285280981 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33805530187992379112426 rfl
  have hBridge5 : (rdn q11EdgeS001G026082F04AtanRatio) = N3.frac (18580600766) 1099511627776 := root129_rdn_cert (18580600766 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18580600766 : Int) * 549755813888 = (9290300383 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082F04AtanRatio) = q11EdgeS001G026082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082F04AtanUp_exact : rup q11EdgeS001G026082F04AtanRatio = q11EdgeS001G026082F04AtanUp := by
  have hBridge1 : q11EdgeS001G026082F04AtanRatio = N3.frac (584512618650000000000) (34588678206934285280981) := rfl
  have hInt2 : 0 < (34588678206934285280981 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18580600767 : Int)-1) * 34588678206934285280981 < (584512618650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783148018941906168553 rfl
  have hInt4 : (584512618650000000000 : Int) * 1099511627776 ≤ (18580600767 : Int) * 34588678206934285280981 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33805530187992379112427 rfl
  have hBridge5 : (rup q11EdgeS001G026082F04AtanRatio) = N3.frac (18580600767) 1099511627776 := root129_rup_cert (18580600767 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082F04AtanUp = N3.frac (18580600767) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18580600767 : Int) * 1099511627776 = (18580600767 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082F04AtanRatio) = q11EdgeS001G026082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082F04AtanH0 : Rat := ((1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931 : Rat) / (495 * 2 ^ 390))
def q11EdgeS001G026082F04AtanH1 : Rat := ((1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341 : Rat) / (495 * 2 ^ 312))
def q11EdgeS001G026082F04AtanH2 : Rat := ((2732534175686899146100694061402345405060841610135855880120994141190134291 : Rat) / (495 * 2 ^ 234))
def q11EdgeS001G026082F04AtanH3 : Rat := ((9041033266754417266162523249577561375664400824255 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G026082F04AtanH4 : Rat := ((3323769216809372900921783 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G026082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082F04AtanP1 : Rat := ((86309681206369946689 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G026082F04AtanP2 : Rat := ((7449361069945209576017747314420702062721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G026082F04AtanP3 : Rat := ((642951979138113972855941921399972301024364707602685104280769 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G026082F04AtanP4 : Rat := ((55492980350415237597158626936845410106441403149320830891984104788365704217923841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G026082F04AtanP5 : Rat := ((4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G026082F04AtanP6 : Rat := ((413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G026082F04AtanH6_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 6 0 = q11EdgeS001G026082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082F04AtanH5_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 5 1 = q11EdgeS001G026082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-86309681206369946689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH6)) = q11EdgeS001G026082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 5 0 q11EdgeS001G026082F04AtanH6 q11EdgeS001G026082F04AtanH5 q11EdgeS001G026082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_faa494ecf2fdc1ee : q11EdgeS001G026082F04AtanH4 = N3.frac (3323769216809372900921783) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanH4_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 4 2 = q11EdgeS001G026082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH4 = N3.frac (3323769216809372900921783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_faa494ecf2fdc1ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-86309681206369946689 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-86309681206369946689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH5) = N3.frac (-86309681206369946689) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-86309681206369946689 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323769216809372900921783 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH5)) = N3.frac (3323769216809372900921783) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323769216809372900921783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323769216809372900921783 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH5)) = q11EdgeS001G026082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 4 1 q11EdgeS001G026082F04AtanH5 q11EdgeS001G026082F04AtanH4 q11EdgeS001G026082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50f572eb94253fef : q11EdgeS001G026082F04AtanH3 = N3.frac (9041033266754417266162523249577561375664400824255) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanH3_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 3 3 = q11EdgeS001G026082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH3 = N3.frac (9041033266754417266162523249577561375664400824255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_50f572eb94253fef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH4 = N3.frac (3323769216809372900921783) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_faa494ecf2fdc1ee
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-86309681206369946689 : Int) * (3323769216809372900921783 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-286873461506362888968093264919972636668826487 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH4) = N3.frac (-286873461506362888968093264919972636668826487) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-286873461506362888968093264919972636668826487 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041033266754417266162523249577561375664400824255 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH4)) = N3.frac (9041033266754417266162523249577561375664400824255) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041033266754417266162523249577561375664400824255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041033266754417266162523249577561375664400824255 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH4)) = q11EdgeS001G026082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 3 2 q11EdgeS001G026082F04AtanH4 q11EdgeS001G026082F04AtanH3 q11EdgeS001G026082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cbc219f3c0d4d863 : q11EdgeS001G026082F04AtanH2 = N3.frac (2732534175686899146100694061402345405060841610135855880120994141190134291) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanH2_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 2 4 = q11EdgeS001G026082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH2 = N3.frac (2732534175686899146100694061402345405060841610135855880120994141190134291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cbc219f3c0d4d863
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH3 = N3.frac (9041033266754417266162523249577561375664400824255) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_50f572eb94253fef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-86309681206369946689 : Int) * (9041033266754417266162523249577561375664400824255 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-111475528432822744693852011871334821959508568723439144673090286877385 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH3) = N3.frac (-111475528432822744693852011871334821959508568723439144673090286877385) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-111475528432822744693852011871334821959508568723439144673090286877385 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732534175686899146100694061402345405060841610135855880120994141190134291 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH3)) = N3.frac (2732534175686899146100694061402345405060841610135855880120994141190134291) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732534175686899146100694061402345405060841610135855880120994141190134291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732534175686899146100694061402345405060841610135855880120994141190134291 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH3)) = q11EdgeS001G026082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 2 3 q11EdgeS001G026082F04AtanH3 q11EdgeS001G026082F04AtanH2 q11EdgeS001G026082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1079bfe3b2cbc6c4 : q11EdgeS001G026082F04AtanH1 = N3.frac (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanH1_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 1 5 = q11EdgeS001G026082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH1 = N3.frac (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1079bfe3b2cbc6c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH2 = N3.frac (2732534175686899146100694061402345405060841610135855880120994141190134291) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cbc219f3c0d4d863
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-86309681206369946689 : Int) * (2732534175686899146100694061402345405060841610135855880120994141190134291 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-235844153589047153341499235054750700240117938784322081560426745756946186790460523646420812499 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH2) = N3.frac (-235844153589047153341499235054750700240117938784322081560426745756946186790460523646420812499) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-235844153589047153341499235054750700240117938784322081560426745756946186790460523646420812499 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH2)) = N3.frac (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH2)) = q11EdgeS001G026082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 1 4 q11EdgeS001G026082F04AtanH2 q11EdgeS001G026082F04AtanH1 q11EdgeS001G026082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_af743b2b2c424aa9 : q11EdgeS001G026082F04AtanH0 = N3.frac (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanH0_exact : hsum (-q11EdgeS001G026082F04AtanDown ^ 2) 0 6 = q11EdgeS001G026082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge8 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (-86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082F04AtanH0 = N3.frac (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af743b2b2c424aa9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082F04AtanH1 = N3.frac (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1079bfe3b2cbc6c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-86309681206369946689 : Int) * (1376474550092310029390324834819539385664784281236402033548368734545908111445263018983340861783341 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-118803079607148778711094841773793496277764578202505488046752474218579054205306549711600694063960501449564399638307949 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH1) = N3.frac (-118803079607148778711094841773793496277764578202505488046752474218579054205306549711600694063960501449564399638307949) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-118803079607148778711094841773793496277764578202505488046752474218579054205306549711600694063960501449564399638307949 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH1)) = N3.frac (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082F04AtanDown ^ 2)) * q11EdgeS001G026082F04AtanH1)) = q11EdgeS001G026082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082F04AtanDown ^ 2) 0 5 q11EdgeS001G026082F04AtanH1 q11EdgeS001G026082F04AtanH0 q11EdgeS001G026082F04AtanH1_exact hBridge33
theorem q11EdgeS001G026082F04AtanP0_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a5a3df3a80fea16b : q11EdgeS001G026082F04AtanP1 = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP1_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP1 = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5a3df3a80fea16b
  have hBridge2 : q11EdgeS001G026082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP0 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (86309681206369946689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (86309681206369946689 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP0 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 0 q11EdgeS001G026082F04AtanP0 q11EdgeS001G026082F04AtanP1 q11EdgeS001G026082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_468eee58c34dfd2d : q11EdgeS001G026082F04AtanP2 = N3.frac (7449361069945209576017747314420702062721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP2_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP2 = N3.frac (7449361069945209576017747314420702062721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_468eee58c34dfd2d
  have hBridge2 : q11EdgeS001G026082F04AtanP1 = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a5a3df3a80fea16b
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (86309681206369946689 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7449361069945209576017747314420702062721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP1 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (7449361069945209576017747314420702062721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7449361069945209576017747314420702062721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7449361069945209576017747314420702062721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP1 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 1 q11EdgeS001G026082F04AtanP1 q11EdgeS001G026082F04AtanP2 q11EdgeS001G026082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_774dbb533b94fafe : q11EdgeS001G026082F04AtanP3 = N3.frac (642951979138113972855941921399972301024364707602685104280769) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP3_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP3 = N3.frac (642951979138113972855941921399972301024364707602685104280769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_774dbb533b94fafe
  have hBridge2 : q11EdgeS001G026082F04AtanP2 = N3.frac (7449361069945209576017747314420702062721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_468eee58c34dfd2d
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7449361069945209576017747314420702062721 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (642951979138113972855941921399972301024364707602685104280769 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP2 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (642951979138113972855941921399972301024364707602685104280769) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (642951979138113972855941921399972301024364707602685104280769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (642951979138113972855941921399972301024364707602685104280769 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP2 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 2 q11EdgeS001G026082F04AtanP2 q11EdgeS001G026082F04AtanP3 q11EdgeS001G026082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_23306de1e63fb850 : q11EdgeS001G026082F04AtanP4 = N3.frac (55492980350415237597158626936845410106441403149320830891984104788365704217923841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP4_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP4 = N3.frac (55492980350415237597158626936845410106441403149320830891984104788365704217923841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23306de1e63fb850
  have hBridge2 : q11EdgeS001G026082F04AtanP3 = N3.frac (642951979138113972855941921399972301024364707602685104280769) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_774dbb533b94fafe
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (642951979138113972855941921399972301024364707602685104280769 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (55492980350415237597158626936845410106441403149320830891984104788365704217923841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP3 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (55492980350415237597158626936845410106441403149320830891984104788365704217923841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (55492980350415237597158626936845410106441403149320830891984104788365704217923841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (55492980350415237597158626936845410106441403149320830891984104788365704217923841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP3 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 3 q11EdgeS001G026082F04AtanP3 q11EdgeS001G026082F04AtanP4 q11EdgeS001G026082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0250ad05b14358f9 : q11EdgeS001G026082F04AtanP5 = N3.frac (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP5_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP5 = N3.frac (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0250ad05b14358f9
  have hBridge2 : q11EdgeS001G026082F04AtanP4 = N3.frac (55492980350415237597158626936845410106441403149320830891984104788365704217923841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_23306de1e63fb850
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (55492980350415237597158626936845410106441403149320830891984104788365704217923841 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP4 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP4 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 4 q11EdgeS001G026082F04AtanP4 q11EdgeS001G026082F04AtanP5 q11EdgeS001G026082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7c799844f8fafd27 : q11EdgeS001G026082F04AtanP6 = N3.frac (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanP6_exact : (q11EdgeS001G026082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G026082F04AtanP6 = N3.frac (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7c799844f8fafd27
  have hBridge2 : q11EdgeS001G026082F04AtanP5 = N3.frac (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0250ad05b14358f9
  have hBridge3 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9290300383 : Int) * (9290300383 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (86309681206369946689 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082F04AtanDown ^ 2) = (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanDown) := pow_two q11EdgeS001G026082F04AtanDown
  have hBridge10 : (q11EdgeS001G026082F04AtanDown ^ 2) = N3.frac (86309681206369946689) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4789581443235690771078884719256028791434360204510930464369790119090360464999781205893606505432112449 : Int) * (86309681206369946689 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082F04AtanP5 * (q11EdgeS001G026082F04AtanDown ^ 2)) = N3.frac (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082F04AtanP5 * (q11EdgeS001G026082F04AtanDown ^ 2)) = q11EdgeS001G026082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082F04AtanDown ^ 2) 5 q11EdgeS001G026082F04AtanP5 q11EdgeS001G026082F04AtanP6 q11EdgeS001G026082F04AtanP5_exact hBridge19
def q11EdgeS001G026082F04AtanSeries : QI := ⟨((3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Rat) / (495 * 2 ^ 507)), ((3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS001G026082F04AtanShifted : QI := ⟨((3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Rat) / (495 * 2 ^ 507)), ((3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS001G026082F04AtanPositive : QI := ⟨((6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Rat) / (9441375732421875 * 2 ^ 507)), ((6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Rat) / (9441375732421875 * 2 ^ 507))⟩
def q11EdgeS001G026082F04AtanValue : QI := ⟨((1708529993825 : Rat) / 1099511627776), ((1708529993827 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_52070b88e9ed5e31 : q11EdgeS001G026082F04AtanSeries.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bdab1bd6438282f5 : q11EdgeS001G026082F04AtanSeries.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanSeries_exact : atser q11EdgeS001G026082F04AtanRatio = q11EdgeS001G026082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082F04AtanRatio q11EdgeS001G026082F04AtanDown q11EdgeS001G026082F04AtanUp q11EdgeS001G026082F04AtanH0 q11EdgeS001G026082F04AtanP6 q11EdgeS001G026082F04AtanSeries
    q11EdgeS001G026082F04AtanDown_exact q11EdgeS001G026082F04AtanUp_exact q11EdgeS001G026082F04AtanH0_exact q11EdgeS001G026082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04AtanDown = N3.frac (9290300383) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082F04AtanUp = N3.frac (18580600767) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082F04AtanH0 = N3.frac (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_af743b2b2c424aa9
  have hBridge7 : q11EdgeS001G026082F04AtanP6 = N3.frac (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7c799844f8fafd27
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9290300383 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9290300383 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (9290300383 : Int) * (1248136753222169952666288895530775891848648375510142844952555182572285886666826325619892354260690166999304410333281622931 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (11595565356496301995346715597338214256328664581034207892847433029479942498086311206300968651206861540317971724052875419162730882573 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) = N3.frac (11595565356496301995346715597338214256328664581034207892847433029479942498086311206300968651206861540317971724052875419162730882573) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9290300383 : Int) * (413387247477617745369635750044401144841958555120591184640682308465420622767939431286270595280298099761287404008783231361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3840491703568627923735123485207992222930886039106954893853754567717621353957086218599641893974191428566460578035874589677075911263 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) = N3.frac (3840491703568627923735123485207992222930886039106954893853754567717621353957086218599641893974191428566460578035874589677075911263) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3840491703568627923735123485207992222930886039106954893853754567717621353957086218599641893974191428566460578035874589677075911263 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (295422438736048301825778729631384017148529695315919607219519582132124719535160478353818607228783956043573890618144199205928916251 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat)) = N3.frac (295422438736048301825778729631384017148529695315919607219519582132124719535160478353818607228783956043573890618144199205928916251) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((11595565356496301995346715597338214256328664581034207892847433029479942498086311206300968651206861540317971724052875419162730882573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (295422438736048301825778729631384017148529695315919607219519582132124719535160478353818607228783956043573890618144199205928916251 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) - ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat))) = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((11595565356496301995346715597338214256328664581034207892847433029479942498086311206300968651206861540317971724052875419162730882573 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (295422438736048301825778729631384017148529695315919607219519582132124719535160478353818607228783956043573890618144199205928916251 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (3504544588124322906377823717386127118634521816088990989718015902027481803315799482682803001265641725926901574413609180213699438551059295936055591922011957 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) + ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat))) = N3.frac (3504544588124322906377823717386127118634521816088990989718015902027481803315799482682803001265641725926901574413609180213699438551059295936055591922011957) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18580600767 : Int) * 549755813888 - (9290300383 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G026082F04AtanUp - q11EdgeS001G026082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((3504544588124322906377823717386127118634521816088990989718015902027481803315799482682803001265641725926901574413609180213699438551059295936055591922011957 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 507 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * ((495 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) + ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F04AtanUp - q11EdgeS001G026082F04AtanDown)) = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082F04AtanSeries.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52070b88e9ed5e31
  have hBridge52 : q11EdgeS001G026082F04AtanSeries.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdab1bd6438282f5
  have hInt53 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) - ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat))) = q11EdgeS001G026082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanH0) + ((q11EdgeS001G026082F04AtanDown * q11EdgeS001G026082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G026082F04AtanUp - q11EdgeS001G026082F04AtanDown)) = q11EdgeS001G026082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_cd31eb856090b6a7 : q11EdgeS001G026082F04AtanShifted.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37b5346ec6be0d00 : q11EdgeS001G026082F04AtanShifted.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanShifted_exact : atanS q11EdgeS001G026082F04AtanReduced = q11EdgeS001G026082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082F04AtanReduced q11EdgeS001G026082F04AtanRatio q11EdgeS001G026082F04AtanIndex q11EdgeS001G026082F04AtanSeries q11EdgeS001G026082F04AtanShifted
    q11EdgeS001G026082F04AtanIndex_exact q11EdgeS001G026082F04AtanRatio_exact q11EdgeS001G026082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04AtanSeries.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_52070b88e9ed5e31
  have hBridge5 : q11EdgeS001G026082F04AtanSeries.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_bdab1bd6438282f5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082F04AtanSeries.lo) = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082F04AtanSeries.hi) = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082F04AtanShifted.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd31eb856090b6a7
  have hBridge17 : q11EdgeS001G026082F04AtanShifted.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37b5346ec6be0d00
  have hInt18 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082F04AtanSeries.lo) = q11EdgeS001G026082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082F04AtanSeries.hi) = q11EdgeS001G026082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a688b468c5e15d41 : q11EdgeS001G026082F04AtanPositive.lo = N3.frac (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c41912c3d58deec : q11EdgeS001G026082F04AtanPositive.hi = N3.frac (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G026082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082F04AtanPositive_exact : atanP q11EdgeS001G026082F04AtanMagnitude = q11EdgeS001G026082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082F04AtanMagnitude q11EdgeS001G026082F04AtanReduced q11EdgeS001G026082F04AtanShifted q11EdgeS001G026082F04AtanPositive
    q11EdgeS001G026082F04AtanReduced_exact q11EdgeS001G026082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04AtanMagnitude = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (1 : Int) * 584512618650000000000 < (34588678206934285280981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34004165588284285280980 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082F04AtanShifted.lo = N3.frac (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cd31eb856090b6a7
  have hBridge24 : q11EdgeS001G026082F04AtanShifted.hi = N3.frac (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_37b5346ec6be0d00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (3504544588312953952814153814375127439526564946136055940965472044565968460422068893170569600625938542457227322182666105373012949089785705599293836700651317 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Int) * 100000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F04AtanShifted.hi) = N3.frac (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (3504544588124322906377531249171778430815714295146655919541038857629119042904652158296492197793301917053331293992452684097216300399347333178841722294923467 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Int) * 200000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F04AtanShifted.lo) = N3.frac (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082F04AtanPositive.lo = N3.frac (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a688b468c5e15d41
  have hBridge46 : q11EdgeS001G026082F04AtanPositive.hi = N3.frac (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c41912c3d58deec
  have hInt47 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082F04AtanShifted.hi) = q11EdgeS001G026082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082F04AtanShifted.lo) = q11EdgeS001G026082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082F04AtanValue_exact : atanI q11EdgeS001G026082F04AtanArgument = q11EdgeS001G026082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082F04AtanArgument q11EdgeS001G026082F04AtanMagnitude q11EdgeS001G026082F04AtanPositive q11EdgeS001G026082F04AtanValue
    q11EdgeS001G026082F04AtanMagnitude_exact q11EdgeS001G026082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04AtanArgument = N3.frac (34588678206934285280981) (584512618650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (584512618650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 584512618649999999999 rfl
  have hInt7 : (0 : Int) * 584512618650000000000 ≤ (34588678206934285280981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34588678206934285280981 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082F04AtanPositive.lo = N3.frac (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a688b468c5e15d41
  have hBridge10 : q11EdgeS001G026082F04AtanPositive.hi = N3.frac (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2c41912c3d58deec
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1708529993825 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) ≤ (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3207839191764623288639422583079346028232480968751538135315093323179428457083671210385282551997757554754949567316748905491125519622363957135020638842779623540673222803456 rfl
  have hInt13 : (6147037517609010897764124576140932654888605095105534837213139674864852156473098974135785318604960892758912023808118661997061345324943161621000916406163615689258931182431 : Int) * 1099511627776 < ((1708529993825 : Int)+1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 748040571195802066967337426514554314412142597633513307053630376057842610348735783431169341804299471098783119800297567041986155158430158005110272184420376459326777196543 rfl
  have hBridge14 : (rdn q11EdgeS001G026082F04AtanPositive.lo) = N3.frac (1708529993825) 1099511627776 := root129_rdn_cert (1708529993825 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1708529993827 : Int)-1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) < (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3207839213518435778939771953707886061314933451978986792310237457358673032097476756625300673710283103628329478921572081390727339086132226280001776245814145166925723860991 rfl
  have hInt17 : (6147037517612608749469172807452441725344748076576489416239298301175644933397722910603660467178524230550181631226923972403959797134293163965440845248316484771124136518817 : Int) * 1099511627776 ≤ (1708529993827 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 748040549441989576666988055886014281329690114406064650058486241878598035334930237191151220091773922225403208195474391142384335694661888860129134781385854833074276139008 rfl
  have hBridge18 : (rup q11EdgeS001G026082F04AtanPositive.hi) = N3.frac (1708529993827) 1099511627776 := root129_rup_cert (1708529993827 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082F04AtanValue.lo = N3.frac (1708529993825) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G026082F04AtanValue.hi = N3.frac (1708529993827) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708529993825 : Int) * 1099511627776 = (1708529993825 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082F04AtanPositive.lo) = q11EdgeS001G026082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708529993827 : Int) * 1099511627776 = (1708529993827 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082F04AtanPositive.hi) = q11EdgeS001G026082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082F04 : EV := ⟨⟨((1816720782165 : Rat) / 274877906944), ((113545048889 : Rat) / 17179869184)⟩, ⟨((4247696298249 : Rat) / 2199023255552), ((4247696298317 : Rat) / 2199023255552)⟩, ⟨((1708529993825 : Rat) / 1099511627776), ((1708529993827 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G026082F04AtU_exact : edge q11EdgeS001G026082F04U q11EdgeS001G026082Y = q11EdgeS001G026082F04 := by
  refine q11Edge082_exact q11EdgeS001G026082F04U q11EdgeS001G026082Y q11EdgeS001G026082F04LogArgument q11EdgeS001G026082F04AtanArgument q11EdgeS001G026082F04LogValue q11EdgeS001G026082F04AtanValue q11EdgeS001G026082F04
    q11EdgeS001G026082F04LogArgument_exact q11EdgeS001G026082F04AtanArgument_exact q11EdgeS001G026082F04LogValue_exact q11EdgeS001G026082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082F04U = N3.frac (34588678206934285280981) (5013030071942223845000) := rfl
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
  have hInt18 : (0 : Int) * 5013030071942223845000 ≤ (34588678206934285280981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34588678206934285280981 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082F04LogValue.lo = N3.frac (4247696298249) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082F04LogValue.hi = N3.frac (4247696298317) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247696298249 : Int) * (2199023255552 : Int) = (4247696298249 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) = N3.frac (4247696298249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247696298317 : Int) * (2199023255552 : Int) = (4247696298317 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) = N3.frac (4247696298317) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082F04AtanValue.lo = N3.frac (1708529993825) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G026082F04AtanValue.hi = N3.frac (1708529993827) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247696298249 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048673042697 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048673042697) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34588678206934285280981 : Int) * (2048673042697 : Int) * (11023769708982465851282623037440000 : Int) = (70860892625067476430916366855045757 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) - (1 : Rat))) = N3.frac (70860892625067476430916366855045757) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (1708529993825 : Int) * (8612320085142551446314549248 : Int) = (1560402094894873562244140625 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.lo) = N3.frac (1560402094894873562244140625) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11023769708982465851282623037440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70860892625067476430916366855045757 : Int) * 8612320085142551446314549248 + (1560402094894873562244140625 : Int) * 11023769708982465851282623037440000) * (11023769708982465851282623037440000 : Int) = (72858207306532914590588866855045757 : Int) * 11023769708982465851282623037440000 * 8612320085142551446314549248 := rfl
  have hBridge57 : ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.lo)) = N3.frac (72858207306532914590588866855045757) (11023769708982465851282623037440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247696298317 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048673042765 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048673042765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34588678206934285280981 : Int) * (2048673042765 : Int) * (2204753941796493170256524607488000 : Int) = (14172178525483901309797579650830493 : Int) * 5013030071942223845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) - (1 : Rat))) = N3.frac (14172178525483901309797579650830493) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (1708529993827 : Int) * (8612320085142551446314549248 : Int) = (1560402094896700164177421875 : Int) * 1002606014388444769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.hi) = N3.frac (1560402094896700164177421875) (8612320085142551446314549248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8612320085142551446314549248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2204753941796493170256524607488000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14172178525483901309797579650830493 : Int) * 8612320085142551446314549248 + (1560402094896700164177421875 : Int) * 2204753941796493170256524607488000) * (2204753941796493170256524607488000 : Int) = (14571641461777456551826999650830493 : Int) * 2204753941796493170256524607488000 * 8612320085142551446314549248 := rfl
  have hBridge77 : ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.hi)) = N3.frac (14571641461777456551826999650830493) (2204753941796493170256524607488000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11023769708982465851282623037440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7266883128660 : Int) * 11023769708982465851282623037440000 ≤ (72858207306532914590588866855045757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9422369969667633971314601001746432 rfl
  have hInt80 : (72858207306532914590588866855045757 : Int) * 1099511627776 < ((7266883128660 : Int)+1) * 11023769708982465851282623037440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1601399739314831879968022035693567 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.lo))) = N3.frac (7266883128660) 1099511627776 := root129_rdn_cert (7266883128660 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2204753941796493170256524607488000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7266883128896 : Int)-1) * 2204753941796493170256524607488000 < (14571641461777456551826999650830493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1498333148189003379859802520813567 rfl
  have hInt84 : (14571641461777456551826999650830493 : Int) * 1099511627776 ≤ (7266883128896 : Int) * 2204753941796493170256524607488000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706420793607489790396722086674432 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.hi))) = N3.frac (7266883128896) 1099511627776 := root129_rup_cert (7266883128896 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082F04.g.lo = N3.frac (1816720782165) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7266883128660 : Int) * 274877906944 = (1816720782165 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.lo))) = q11EdgeS001G026082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082F04.g.hi = N3.frac (113545048889) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7266883128896 : Int) * 17179869184 = (113545048889 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082F04AtanValue.hi))) = q11EdgeS001G026082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082F04.l.lo = N3.frac (4247696298249) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247696298249 : Int) * 2199023255552 = (4247696298249 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.lo) = q11EdgeS001G026082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082F04.l.hi = N3.frac (4247696298317) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247696298317 : Int) * 2199023255552 = (4247696298317 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082F04LogValue.hi) = q11EdgeS001G026082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082F04.a.lo = N3.frac (1708529993825) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708529993825 : Int) * 1099511627776 = (1708529993825 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G026082F04AtanValue.lo = q11EdgeS001G026082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082F04.a.hi = N3.frac (1708529993827) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708529993827 : Int) * 1099511627776 = (1708529993827 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G026082F04AtanValue.hi = q11EdgeS001G026082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082F04_exact : edge (q11EdgeS001G026082X + frequencyEdge 4) q11EdgeS001G026082Y = q11EdgeS001G026082F04 := by
  rw [q11EdgeS001G026082F04U_exact]
  exact q11EdgeS001G026082F04AtU_exact

end Li2Lean.P0.Q11Data
end
