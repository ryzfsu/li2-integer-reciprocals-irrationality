/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G012.Coordinates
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
def q11EdgeS000G012082P03U : Rat := ((556665231533886090639 : Rat) / 312528726091478211250)
def q11EdgeS000G012082P03LogArgument : Rat := ((309923255778775286611565165495794523428321 : Rat) / 97674204632362213645810998133499626562500)
def q11EdgeS000G012082P03AtanArgument : Rat := ((556665231533886090639 : Rat) / 6861179206250000000)
theorem q11EdgeS000G012082P03U_exact : q11EdgeS000G012082X - pinnedEdge 3 = q11EdgeS000G012082P03U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (20 : Int) * 1250114904365912845000) * (312528726091478211250 : Int) = (556665231533886090639 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 3) = N3.frac (556665231533886090639) (312528726091478211250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P03U = N3.frac (556665231533886090639) (312528726091478211250) := rfl
  have hInt9 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (556665231533886090639 : Int) * 312528726091478211250 = (556665231533886090639 : Int) * 312528726091478211250 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 3) = q11EdgeS000G012082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P03LogArgument_exact : q11EdgeS000G012082P03U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P03LogArgument := by
  have hBridge1 : q11EdgeS000G012082P03U = N3.frac (556665231533886090639) (312528726091478211250) := rfl
  have hInt2 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (556665231533886090639 : Int) * (556665231533886090639 : Int) * (97674204632362213645810998133499626562500 : Int) = (309876179998675009231526102995794523428321 : Int) * 312528726091478211250 * 312528726091478211250 := rfl
  have hBridge6 : (q11EdgeS000G012082P03U * q11EdgeS000G012082P03U) = N3.frac (309876179998675009231526102995794523428321) (97674204632362213645810998133499626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03U ^ 2) = (q11EdgeS000G012082P03U * q11EdgeS000G012082P03U) := pow_two q11EdgeS000G012082P03U
  have hBridge8 : (q11EdgeS000G012082P03U ^ 2) = N3.frac (309876179998675009231526102995794523428321) (97674204632362213645810998133499626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((309876179998675009231526102995794523428321 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 97674204632362213645810998133499626562500) * (97674204632362213645810998133499626562500 : Int) = (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P03U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P03LogArgument = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := rfl
  have hInt23 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 = (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 := rfl
  have hBridge26 : ((q11EdgeS000G012082P03U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P03AtanArgument_exact : q11EdgeS000G012082P03U / q11EdgeS000G012082Y = q11EdgeS000G012082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P03U = N3.frac (556665231533886090639) (312528726091478211250) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (556665231533886090639 : Int) * 250022980873182569 * (6861179206250000000 : Int) = (556665231533886090639 : Int) * 312528726091478211250 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P03U / q11EdgeS000G012082Y) = N3.frac (556665231533886090639) (6861179206250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P03AtanArgument = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hInt10 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (556665231533886090639 : Int) * 6861179206250000000 = (556665231533886090639 : Int) * 6861179206250000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P03U / q11EdgeS000G012082Y) = q11EdgeS000G012082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P03LogK : Int := 2
def q11EdgeS000G012082P03LogDown : Rat := ((436098027019 : Rat) / 549755813888)
def q11EdgeS000G012082P03LogUp : Rat := ((872196054039 : Rat) / 1099511627776)
def q11EdgeS000G012082P03LogY : Rat := ((-113657786869 : Rat) / 985853840907)
theorem q11EdgeS000G012082P03LogK_exact : logRed q11EdgeS000G012082P03LogArgument = q11EdgeS000G012082P03LogK := by
  have hBridge1 : q11EdgeS000G012082P03LogArgument = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := rfl
  have hInt2 : (97674204632362213645810998133499626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9861474864608648661510491011681819088919 : Int) * 309923255778775286611565165495794523428321 + (31290763086566575923538637426737471074478 : Int) * 97674204632362213645810998133499626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P03LogArgument.num = (309923255778775286611565165495794523428321 : Int) ∧ q11EdgeS000G012082P03LogArgument.den = (97674204632362213645810998133499626562500 : Nat) := N3.canonical hInt2 (-9861474864608648661510491011681819088919) (31290763086566575923538637426737471074478) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 309923255778775286611565165495794523428321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (309923255778775286611565165495794523428321 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 309923255778775286611565165495794523428321 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97674204632362213645810998133499626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97674204632362213645810998133499626562500 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97674204632362213645810998133499626562500 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195348409264724427291621996266999253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (309923255778775286611565165495794523428321 : Int) * 1 * (195348409264724427291621996266999253125000 : Int) = (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P03LogArgument / pow2z (1 : Int)) = N3.frac (309923255778775286611565165495794523428321) (195348409264724427291621996266999253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (195348409264724427291621996266999253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195348409264724427291621996266999253124999 rfl
  have hInt41 : (4 : Int) * 195348409264724427291621996266999253125000 < (309923255778775286611565165495794523428321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148376130277428150668207511419386557784962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 309923255778775286611565165495794523428321 : Int) - (Nat.log2 97674204632362213645810998133499626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G012082P03LogDown_exact : rdn (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK) = q11EdgeS000G012082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogArgument = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := rfl
  have hInt10 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309923255778775286611565165495794523428321 : Int) * 1 * (390696818529448854583243992533998506250000 : Int) = (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK) = N3.frac (309923255778775286611565165495794523428321) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390696818529448854583243992533998506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872196054038 : Int) * 390696818529448854583243992533998506250000 ≤ (309923255778775286611565165495794523428321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372961067558673259857636827663110031144096 rfl
  have hInt18 : (309923255778775286611565165495794523428321 : Int) * 1099511627776 < ((872196054038 : Int)+1) * 390696818529448854583243992533998506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17735750970775594725607164870888475105903 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK)) = N3.frac (872196054038) 1099511627776 := root129_rdn_cert (872196054038 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P03LogDown = N3.frac (436098027019) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872196054038 : Int) * 549755813888 = (436098027019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK)) = q11EdgeS000G012082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P03LogUp_exact : rup (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK) = q11EdgeS000G012082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogArgument = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := rfl
  have hInt10 : (97674204632362213645810998133499626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (390696818529448854583243992533998506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (309923255778775286611565165495794523428321 : Int) * 1 * (390696818529448854583243992533998506250000 : Int) = (309923255778775286611565165495794523428321 : Int) * 97674204632362213645810998133499626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK) = N3.frac (309923255778775286611565165495794523428321) (390696818529448854583243992533998506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (390696818529448854583243992533998506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872196054039 : Int)-1) * 390696818529448854583243992533998506250000 < (309923255778775286611565165495794523428321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372961067558673259857636827663110031144095 rfl
  have hInt18 : (309923255778775286611565165495794523428321 : Int) * 1099511627776 ≤ (872196054039 : Int) * 390696818529448854583243992533998506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17735750970775594725607164870888475105904 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK)) = N3.frac (872196054039) 1099511627776 := root129_rup_cert (872196054039 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P03LogUp = N3.frac (872196054039) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872196054039 : Int) * 1099511627776 = (872196054039 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P03LogArgument / pow2z q11EdgeS000G012082P03LogK)) = q11EdgeS000G012082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P03LogY_exact : logCoordinate q11EdgeS000G012082P03LogDown = q11EdgeS000G012082P03LogY := by
  have hBridge1 : q11EdgeS000G012082P03LogDown = N3.frac (436098027019) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436098027019 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113657786869 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P03LogDown - (1 : Rat)) = N3.frac (-113657786869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436098027019 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985853840907 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P03LogDown + (1 : Rat)) = N3.frac (985853840907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113657786869 : Int) * 549755813888 * (985853840907 : Int) = (-113657786869 : Int) * 549755813888 * (985853840907 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P03LogDown - (1 : Rat)) / (q11EdgeS000G012082P03LogDown + (1 : Rat))) = N3.frac (-113657786869) (985853840907) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P03LogDown = ((q11EdgeS000G012082P03LogDown - (1 : Rat)) / (q11EdgeS000G012082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P03LogDown = N3.frac (-113657786869) (985853840907) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt23 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113657786869 : Int) * 985853840907 = (-113657786869 : Int) * 985853840907 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P03LogDown = q11EdgeS000G012082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P03LogH0 : Rat := ((10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196 : Rat) / 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905)
def q11EdgeS000G012082P03LogH1 : Rat := ((3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331 : Rat) / 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345)
def q11EdgeS000G012082P03LogH2 : Rat := ((2162710395162220243422043875690623950796191984561241133101942912957884256 : Rat) / 10710801886779987278227599809215589266410475633117485164785238880356896905)
def q11EdgeS000G012082P03LogH3 : Rat := ((318158703087708471075626732924145696855045079975 : Rat) / 2204077780819772317013061091872905452267478333469)
def q11EdgeS000G012082P03LogH4 : Rat := ((36388042372341954181204 : Rat) / 323969265210361488860883)
def q11EdgeS000G012082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P03LogP1 : Rat := ((12918092515959028823161 : Rat) / 971907795631084466582649)
def q11EdgeS000G012082P03LogP2 : Rat := ((166877114250876671350210481763483572610031921 : Rat) / 944604763208473850148454753659816622400347857201)
def q11EdgeS000G012082P03LogP3 : Rat := ((2155734000689089722849790964380942462874392875165126121379274122281 : Rat) / 918068733152570338133794269361336222835183625695784442695877618316305449)
def q11EdgeS000G012082P03LogP4 : Rat := ((27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241 : Rat) / 892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401)
def q11EdgeS000G012082P03LogP5 : Rat := ((359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801 : Rat) / 867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249)
def q11EdgeS000G012082P03LogP6 : Rat := ((4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961 : Rat) / 842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601)
theorem q11EdgeS000G012082P03LogH6_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 6 0 = q11EdgeS000G012082P03LogH6 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P03LogH5_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 5 1 = q11EdgeS000G012082P03LogH5 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971907795631084466582649 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH6)) = q11EdgeS000G012082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 5 0 q11EdgeS000G012082P03LogH6 q11EdgeS000G012082P03LogH5 q11EdgeS000G012082P03LogH6_exact hBridge32
theorem q11EdgeS000G012082P03LogH4_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 4 2 = q11EdgeS000G012082P03LogH4 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH4 = N3.frac (36388042372341954181204) (323969265210361488860883) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (1 : Int) * (971907795631084466582649 : Int) = (1174372046905366256651 : Int) * 971907795631084466582649 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH5) = N3.frac (1174372046905366256651) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323969265210361488860883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 971907795631084466582649 + (1174372046905366256651 : Int) * 9) * (323969265210361488860883 : Int) = (36388042372341954181204 : Int) * 9 * 971907795631084466582649 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH5)) = N3.frac (36388042372341954181204) (323969265210361488860883) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323969265210361488860883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323969265210361488860883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36388042372341954181204 : Int) * 323969265210361488860883 = (36388042372341954181204 : Int) * 323969265210361488860883 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH5)) = q11EdgeS000G012082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 4 1 q11EdgeS000G012082P03LogH5 q11EdgeS000G012082P03LogH4 q11EdgeS000G012082P03LogH5_exact hBridge32
theorem q11EdgeS000G012082P03LogH3_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 3 3 = q11EdgeS000G012082P03LogH3 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH3 = N3.frac (318158703087708471075626732924145696855045079975) (2204077780819772317013061091872905452267478333469) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH4 = N3.frac (36388042372341954181204) (323969265210361488860883) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (323969265210361488860883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (314868254402824616716151584553272207466782619067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (36388042372341954181204 : Int) * (314868254402824616716151584553272207466782619067 : Int) = (470064097840550622782164052981927055466065844 : Int) * 971907795631084466582649 * 323969265210361488860883 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH4) = N3.frac (470064097840550622782164052981927055466065844) (314868254402824616716151584553272207466782619067) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314868254402824616716151584553272207466782619067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2204077780819772317013061091872905452267478333469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 314868254402824616716151584553272207466782619067 + (470064097840550622782164052981927055466065844 : Int) * 7) * (2204077780819772317013061091872905452267478333469 : Int) = (318158703087708471075626732924145696855045079975 : Int) * 7 * 314868254402824616716151584553272207466782619067 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH4)) = N3.frac (318158703087708471075626732924145696855045079975) (2204077780819772317013061091872905452267478333469) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2204077780819772317013061091872905452267478333469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2204077780819772317013061091872905452267478333469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318158703087708471075626732924145696855045079975 : Int) * 2204077780819772317013061091872905452267478333469 = (318158703087708471075626732924145696855045079975 : Int) * 2204077780819772317013061091872905452267478333469 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH4)) = q11EdgeS000G012082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 3 2 q11EdgeS000G012082P03LogH4 q11EdgeS000G012082P03LogH3 q11EdgeS000G012082P03LogH4_exact hBridge32
theorem q11EdgeS000G012082P03LogH2_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 2 4 = q11EdgeS000G012082P03LogH2 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH2 = N3.frac (2162710395162220243422043875690623950796191984561241133101942912957884256) (10710801886779987278227599809215589266410475633117485164785238880356896905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH3 = N3.frac (318158703087708471075626732924145696855045079975) (2204077780819772317013061091872905452267478333469) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2204077780819772317013061091872905452267478333469 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2142160377355997455645519961843117853282095126623497032957047776071379381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (318158703087708471075626732924145696855045079975 : Int) * (2142160377355997455645519961843117853282095126623497032957047776071379381 : Int) = (4110003561244557555304782769501219502819371587548820028979027377300975 : Int) * 971907795631084466582649 * 2204077780819772317013061091872905452267478333469 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH3) = N3.frac (4110003561244557555304782769501219502819371587548820028979027377300975) (2142160377355997455645519961843117853282095126623497032957047776071379381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2142160377355997455645519961843117853282095126623497032957047776071379381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10710801886779987278227599809215589266410475633117485164785238880356896905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2142160377355997455645519961843117853282095126623497032957047776071379381 + (4110003561244557555304782769501219502819371587548820028979027377300975 : Int) * 5) * (10710801886779987278227599809215589266410475633117485164785238880356896905 : Int) = (2162710395162220243422043875690623950796191984561241133101942912957884256 : Int) * 5 * 2142160377355997455645519961843117853282095126623497032957047776071379381 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH3)) = N3.frac (2162710395162220243422043875690623950796191984561241133101942912957884256) (10710801886779987278227599809215589266410475633117485164785238880356896905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10710801886779987278227599809215589266410475633117485164785238880356896905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10710801886779987278227599809215589266410475633117485164785238880356896905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2162710395162220243422043875690623950796191984561241133101942912957884256 : Int) * 10710801886779987278227599809215589266410475633117485164785238880356896905 = (2162710395162220243422043875690623950796191984561241133101942912957884256 : Int) * 10710801886779987278227599809215589266410475633117485164785238880356896905 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH3)) = q11EdgeS000G012082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 2 3 q11EdgeS000G012082P03LogH3 q11EdgeS000G012082P03LogH2 q11EdgeS000G012082P03LogH3_exact hBridge32
theorem q11EdgeS000G012082P03LogH1_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 1 5 = q11EdgeS000G012082P03LogH1 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH1 = N3.frac (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331) (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH2 = N3.frac (2162710395162220243422043875690623950796191984561241133101942912957884256) (10710801886779987278227599809215589266410475633117485164785238880356896905) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10710801886779987278227599809215589266410475633117485164785238880356896905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (2162710395162220243422043875690623950796191984561241133101942912957884256 : Int) * (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) = (27938092969931871142442268324297573404008902429917437008548315640650843590926547835588130053216 : Int) * 971907795631084466582649 * 10710801886779987278227599809215589266410475633117485164785238880356896905 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH2) = N3.frac (27938092969931871142442268324297573404008902429917437008548315640650843590926547835588130053216) (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 + (27938092969931871142442268324297573404008902429917437008548315640650843590926547835588130053216 : Int) * 3) * (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) = (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331 : Int) * 3 * 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH2)) = N3.frac (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331) (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331 : Int) * 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 = (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331 : Int) * 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH2)) = q11EdgeS000G012082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 1 4 q11EdgeS000G012082P03LogH2 q11EdgeS000G012082P03LogH1 q11EdgeS000G012082P03LogH2_exact hBridge32
theorem q11EdgeS000G012082P03LogH0_exact : hsum (q11EdgeS000G012082P03LogY ^ 2) 0 6 = q11EdgeS000G012082P03LogH0 := by
  have hBridge1 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt2 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge6 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge8 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P03LogH0 = N3.frac (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196) (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P03LogH1 = N3.frac (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331) (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345) := rfl
  have hInt19 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12918092515959028823161 : Int) * (3497908710043797798176181194395855941162418159027278971898011791106525704007692979872269248320331 : Int) * (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) = (45186308328724684932511121921760812623551071511058656113105508962990345503137477297607901852569047850737642114879986291 : Int) * 971907795631084466582649 * 10409911851221597781101216778214675103275227769792084604668390426397624581250299296110043354801345 := rfl
  have hBridge23 : ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH1) = N3.frac (45186308328724684932511121921760812623551071511058656113105508962990345503137477297607901852569047850737642114879986291) (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 + (45186308328724684932511121921760812623551071511058656113105508962990345503137477297607901852569047850737642114879986291 : Int) * 1) * (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) = (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196 : Int) * 1 * 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH1)) = N3.frac (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196) (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196 : Int) * 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 = (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196 : Int) * 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P03LogY ^ 2) * q11EdgeS000G012082P03LogH1)) = q11EdgeS000G012082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 0 5 q11EdgeS000G012082P03LogH1 q11EdgeS000G012082P03LogH0 q11EdgeS000G012082P03LogH1_exact hBridge32
theorem q11EdgeS000G012082P03LogP0_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P03LogP0 := by
  have hBridge1 : q11EdgeS000G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P03LogP1_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P03LogP1 := by
  have hBridge1 : q11EdgeS000G012082P03LogP1 = N3.frac (12918092515959028823161) (971907795631084466582649) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12918092515959028823161 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 1 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP0 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12918092515959028823161 : Int) * 971907795631084466582649 = (12918092515959028823161 : Int) * 971907795631084466582649 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP0 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 0 q11EdgeS000G012082P03LogP0 q11EdgeS000G012082P03LogP1 q11EdgeS000G012082P03LogP0_exact hBridge19
theorem q11EdgeS000G012082P03LogP2_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P03LogP2 := by
  have hBridge1 : q11EdgeS000G012082P03LogP2 = N3.frac (166877114250876671350210481763483572610031921) (944604763208473850148454753659816622400347857201) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP1 = N3.frac (12918092515959028823161) (971907795631084466582649) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944604763208473850148454753659816622400347857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12918092515959028823161 : Int) * (12918092515959028823161 : Int) * (944604763208473850148454753659816622400347857201 : Int) = (166877114250876671350210481763483572610031921 : Int) * 971907795631084466582649 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP1 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (166877114250876671350210481763483572610031921) (944604763208473850148454753659816622400347857201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944604763208473850148454753659816622400347857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944604763208473850148454753659816622400347857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (166877114250876671350210481763483572610031921 : Int) * 944604763208473850148454753659816622400347857201 = (166877114250876671350210481763483572610031921 : Int) * 944604763208473850148454753659816622400347857201 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP1 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 1 q11EdgeS000G012082P03LogP1 q11EdgeS000G012082P03LogP2 q11EdgeS000G012082P03LogP1_exact hBridge19
theorem q11EdgeS000G012082P03LogP3_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P03LogP3 := by
  have hBridge1 : q11EdgeS000G012082P03LogP3 = N3.frac (2155734000689089722849790964380942462874392875165126121379274122281) (918068733152570338133794269361336222835183625695784442695877618316305449) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP2 = N3.frac (166877114250876671350210481763483572610031921) (944604763208473850148454753659816622400347857201) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (944604763208473850148454753659816622400347857201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (918068733152570338133794269361336222835183625695784442695877618316305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166877114250876671350210481763483572610031921 : Int) * (12918092515959028823161 : Int) * (918068733152570338133794269361336222835183625695784442695877618316305449 : Int) = (2155734000689089722849790964380942462874392875165126121379274122281 : Int) * 944604763208473850148454753659816622400347857201 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP2 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (2155734000689089722849790964380942462874392875165126121379274122281) (918068733152570338133794269361336222835183625695784442695877618316305449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (918068733152570338133794269361336222835183625695784442695877618316305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918068733152570338133794269361336222835183625695784442695877618316305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2155734000689089722849790964380942462874392875165126121379274122281 : Int) * 918068733152570338133794269361336222835183625695784442695877618316305449 = (2155734000689089722849790964380942462874392875165126121379274122281 : Int) * 918068733152570338133794269361336222835183625695784442695877618316305449 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP2 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 2 q11EdgeS000G012082P03LogP2 q11EdgeS000G012082P03LogP3 q11EdgeS000G012082P03LogP2_exact hBridge19
theorem q11EdgeS000G012082P03LogP4_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P03LogP4 := by
  have hBridge1 : q11EdgeS000G012082P03LogP4 = N3.frac (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241) (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP3 = N3.frac (2155734000689089722849790964380942462874392875165126121379274122281) (918068733152570338133794269361336222835183625695784442695877618316305449) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (918068733152570338133794269361336222835183625695784442695877618316305449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2155734000689089722849790964380942462874392875165126121379274122281 : Int) * (12918092515959028823161 : Int) * (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 : Int) = (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241 : Int) * 918068733152570338133794269361336222835183625695784442695877618316305449 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP3 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241) (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241 : Int) * 892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 = (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241 : Int) * 892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP3 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 3 q11EdgeS000G012082P03LogP3 q11EdgeS000G012082P03LogP4 q11EdgeS000G012082P03LogP3_exact hBridge19
theorem q11EdgeS000G012082P03LogP5_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P03LogP5 := by
  have hBridge1 : q11EdgeS000G012082P03LogP5 = N3.frac (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801) (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP4 = N3.frac (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241) (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27847971260700145832638321206241059118048466504906427070052556602905886530342568638950241 : Int) * (12918092515959028823161 : Int) * (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 : Int) = (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801 : Int) * 892278158676136952665818580989829294566448094553607251828719179405510678392882796809432287554401 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP4 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801) (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801 : Int) * 867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 = (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801 : Int) * 867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP4 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 4 q11EdgeS000G012082P03LogP4 q11EdgeS000G012082P03LogP5 q11EdgeS000G012082P03LogP4_exact hBridge19
theorem q11EdgeS000G012082P03LogP6_exact : (q11EdgeS000G012082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P03LogP6 := by
  have hBridge1 : q11EdgeS000G012082P03LogP6 = N3.frac (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961) (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601) := rfl
  have hBridge2 : q11EdgeS000G012082P03LogP5 = N3.frac (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801) (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249) := rfl
  have hBridge3 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hInt4 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge8 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge10 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge9.trans hBridge8
  have hInt11 : (867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (359742669127492674645584150263284604728706469458720175716200449694030136702361828672730680839540430132667331801 : Int) * (12918092515959028823161 : Int) * (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 : Int) = (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961 : Int) * 867212098288687270594933241510321822079112750747314579338787332067838772755617167832799939078805666088441513946150188249 * 971907795631084466582649 := rfl
  have hBridge15 : (q11EdgeS000G012082P03LogP5 * (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961) (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961 : Int) * 842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 = (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961 : Int) * 842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 := rfl
  have hBridge19 : (q11EdgeS000G012082P03LogP5 * (q11EdgeS000G012082P03LogY ^ 2)) = q11EdgeS000G012082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03LogY ^ 2) 5 q11EdgeS000G012082P03LogP5 q11EdgeS000G012082P03LogP6 q11EdgeS000G012082P03LogP5_exact hBridge19
def q11EdgeS000G012082P03LogPositive : QI := ⟨((634796005225 : Rat) / 549755813888), ((1269592010455 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P03LogPositive_exact : logPos q11EdgeS000G012082P03LogArgument q11EdgeS000G012082P03LogK = q11EdgeS000G012082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P03LogArgument q11EdgeS000G012082P03LogK q11EdgeS000G012082P03LogDown q11EdgeS000G012082P03LogUp q11EdgeS000G012082P03LogY q11EdgeS000G012082P03LogH0 q11EdgeS000G012082P03LogP6 q11EdgeS000G012082P03LogPositive
    q11EdgeS000G012082P03LogDown_exact q11EdgeS000G012082P03LogUp_exact q11EdgeS000G012082P03LogY_exact q11EdgeS000G012082P03LogH0_exact q11EdgeS000G012082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03LogDown = N3.frac (436098027019) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G012082P03LogUp = N3.frac (872196054039) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P03LogY = N3.frac (-113657786869) (985853840907) := rfl
  have hBridge7 : q11EdgeS000G012082P03LogH0 = N3.frac (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196) (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905) := rfl
  have hBridge8 : q11EdgeS000G012082P03LogP6 = N3.frac (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961) (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436098027019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436098027018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985853840907 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985853840906 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113657786869 : Int) * 1 < (0 : Int) * 985853840907 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113657786868 rfl
  have hBridge16 : q11EdgeS000G012082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P03LogY) = N3.frac (113657786869) (985853840907) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113657786869) (985853840907))
  have hInt18 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113657786869 : Int) * (10162660788363409508540065606208848736879866496896395415065624383087776027652004435346940524438635152215888638153298849196 : Int) * (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) = (-1155065533905751913239814812017762612838151726361424160059877527781400055870078970613305256197865479999804843910666302351181940007324 : Int) * 985853840907 * 10117474480034684823607554484287087924256315425385336758952518874124785682148866958049332622586066104365150996038418862905 := rfl
  have hBridge22 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0) = N3.frac (-1155065533905751913239814812017762612838151726361424160059877527781400055870078970613305256197865479999804843910666302351181940007324) (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1155065533905751913239814812017762612838151726361424160059877527781400055870078970613305256197865479999804843910666302351181940007324 : Int) * (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) = (-2310131067811503826479629624035525225676303452722848320119755055562800111740157941226610512395730959999609687821332604702363880014648 : Int) * 1 * 9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) = N3.frac (-2310131067811503826479629624035525225676303452722848320119755055562800111740157941226610512395730959999609687821332604702363880014648) (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830927105788681925605394083815471211408729494644953710227645985726977940149439240032603897949598729960198919909564876639982005296150709940045354145449922107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113657786869 : Int) * (4647189081726988289670587195754774962053028671526149624477737392218399596711651826327848610645337957994533066109731263834022940642961 : Int) * (830927105788681925605394083815471211408729494644953710227645985726977940149439240032603897949598729960198919909564876639982005296150709940045354145449922107 : Int) = (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 985853840907 * 842850198792365403071025886788705648386350527942898494348246441230191300927179763373089719435698860220517124211390042341622604921130101067091601 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) = N3.frac (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109) (830927105788681925605394083815471211408729494644953710227645985726977940149439240032603897949598729960198919909564876639982005296150709940045354145449922107) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985853840907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113657786869 : Int) * (-113657786869 : Int) * (971907795631084466582649 : Int) = (12918092515959028823161 : Int) * 985853840907 * 985853840907 := rfl
  have hBridge37 : (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) = N3.frac (12918092515959028823161) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P03LogY ^ 2) = (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogY) := pow_two q11EdgeS000G012082P03LogY
  have hBridge39 : (q11EdgeS000G012082P03LogY ^ 2) = N3.frac (12918092515959028823161) (971907795631084466582649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971907795631084466582649 - (12918092515959028823161 : Int) * 1) * (971907795631084466582649 : Int) = (958989703115125437759488 : Int) * 1 * 971907795631084466582649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2)) = N3.frac (958989703115125437759488) (971907795631084466582649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (830927105788681925605394083815471211408729494644953710227645985726977940149439240032603897949598729960198919909564876639982005296150709940045354145449922107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971907795631084466582649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (819882855217951177202412922007660837170315141109157742809446733496275590339131173579496550920627603367905312127479195156054902682072124882759966359377936384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958989703115125437759488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 971907795631084466582649 * (819882855217951177202412922007660837170315141109157742809446733496275590339131173579496550920627603367905312127479195156054902682072124882759966359377936384 : Int) = (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 830927105788681925605394083815471211408729494644953710227645985726977940149439240032603897949598729960198919909564876639982005296150709940045354145449922107 * (958989703115125437759488 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))) = N3.frac (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109) (819882855217951177202412922007660837170315141109157742809446733496275590339131173579496550920627603367905312127479195156054902682072124882759966359377936384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (819882855217951177202412922007660837170315141109157742809446733496275590339131173579496550920627603367905312127479195156054902682072124882759966359377936384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * (409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 : Int) = (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 1 * 819882855217951177202412922007660837170315141109157742809446733496275590339131173579496550920627603367905312127479195156054902682072124882759966359377936384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2)))) = N3.frac (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109) (409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G012082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G012082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872196054039 : Int) * 549755813888 - (436098027019 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872196054038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436098027019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872196054038 : Int) = (1 : Int) * 1099511627776 * (436098027019 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) / q11EdgeS000G012082P03LogDown) = N3.frac (1) (872196054038) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2310131067811503826479629624035525225676303452722848320119755055562800111740157941226610512395730959999609687821332604702363880014648 : Int) * 409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 - (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835) * (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) = (-3323087860334859270420665022188281766956345247739752659285045188214755569761303948231736170194053849009679370289981599190004148277206581155398184329319239151 : Int) * 9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 * 409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) = N3.frac (-3323087860334859270420665022188281766956345247739752659285045188214755569761303948231736170194053849009679370289981599190004148277206581155398184329319239151) (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3323087860334859270420665022188281766956345247739752659285045188214755569761303948231736170194053849009679370289981599190004148277206581155398184329319239151 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) * (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Int) = (1579989840659786732797412983130629291889230700991597349299476322759157349624457903965724245674207659481413102259153343002451936597127353566188605427615067370233396099697473 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogK : Rat) * L2.lo)) = N3.frac (1579989840659786732797412983130629291889230700991597349299476322759157349624457903965724245674207659481413102259153343002451936597127353566188605427615067370233396099697473) (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2310131067811503826479629624035525225676303452722848320119755055562800111740157941226610512395730959999609687821332604702363880014648 : Int) * 409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 + (528189226190869857472638433713176594226080695424265322979095061960110720463328476525705220308025586178218313895072922951713387178454299163079109 : Int) * 9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835) * (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) = (-3323087860297886024587304132165197076596422886143927010605346615606218915424096197799303176837254483588117579257506317217349043670586644052906383387903701521 : Int) * 9974351076420746719934689376355697209794106453667845814330995550098331222754660555951075806364488688167786828283491976930173713854835 * 409941427608975588601206461003830418585157570554578871404723366748137795169565586789748275460313801683952656063739597578027451341036062441379983179688968192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) = N3.frac (-3323087860297886024587304132165197076596422886143927010605346615606218915424096197799303176837254483588117579257506317217349043670586644052906383387903701521) (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872196054038 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3323087860297886024587304132165197076596422886143927010605346615606218915424096197799303176837254483588117579257506317217349043670586644052906383387903701521 : Int) * 872196054038 + (1 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) * (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) = (-3323087860281435652105237122668357871939514205755058861570320975790799223645487354719914904919408320862606293150072363967489011981270746743489918075976856081 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 * 872196054038 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) / q11EdgeS000G012082P03LogDown)) = N3.frac (-3323087860281435652105237122668357871939514205755058861570320975790799223645487354719914904919408320862606293150072363967489011981270746743489918075976856081) (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3323087860281435652105237122668357871939514205755058861570320975790799223645487354719914904919408320862606293150072363967489011981270746743489918075976856081 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720) * (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Int) = (1579989840664881606067841049332082709306653519581281065788856705522331107856016439463789327359895212813012858158785911489656662074383900182015230092609775187396539145368767 : Int) * 14347949966314145601042226135134064650480514969410260499165317836184822830934795537641189641110983058938342962230885915230960796936262185448299411289113886720 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) / q11EdgeS000G012082P03LogDown)) + ((q11EdgeS000G012082P03LogK : Rat) * L2.hi)) = N3.frac (1579989840664881606067841049332082709306653519581281065788856705522331107856016439463789327359895212813012858158785911489656662074383900182015230092609775187396539145368767) (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269592010450 : Int) * 1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 ≤ (1579989840659786732797412983130629291889230700991597349299476322759157349624457903965724245674207659481413102259153343002451936597127353566188605427615067370233396099697473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 128879757910326002390660399403480619161984806561469482771633702584937861700740541544398858606800893049481080526692890030954369753529457648415652246824994614938119383810048 rfl
  have hInt115 : (1579989840659786732797412983130629291889230700991597349299476322759157349624457903965724245674207659481413102259153343002451936597127353566188605427615067370233396099697473 : Int) * 1099511627776 < ((1269592010450 : Int)+1) * 1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1239447379685246049710687155292990084962514988342310548352988436028269271681560363458308588551152661002713797310572688737867422556828798257527208479447005385061880616189951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogK : Rat) * L2.lo))) = N3.frac (1269592010450) 1099511627776 := root129_rdn_cert (1269592010450 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269592010455 : Int)-1) * 1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 < (1579989840664881606067841049332082709306653519581281065788856705522331107856016439463789327359895212813012858158785911489656662074383900182015230092609775187396539145368767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 257443610408833507461206302286151133053081385186266227852256769240513827075753784150296835345046184169966226847900112613231236832052643232766087816296195313316895960072191 rfl
  have hInt119 : (1579989840664881606067841049332082709306653519581281065788856705522331107856016439463789327359895212813012858158785911489656662074383900182015230092609775187396539145368767 : Int) * 1099511627776 ≤ (1269592010455 : Int) * 1368327137595572052101347554696470704124499794903780031124622138613207133382300905002707447157953554052194877837265578768821792310358255905942860726272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1110883527186738544640141252410319571071418409717513803272365369372693306306547120852410611812907369882228650989365466155590555478305612673176772909975804686683104039927808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) / q11EdgeS000G012082P03LogDown)) + ((q11EdgeS000G012082P03LogK : Rat) * L2.hi))) = N3.frac (1269592010455) 1099511627776 := root129_rup_cert (1269592010455 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P03LogPositive.lo = N3.frac (634796005225) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G012082P03LogPositive.hi = N3.frac (1269592010455) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269592010450 : Int) * 549755813888 = (634796005225 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogK : Rat) * L2.lo))) = q11EdgeS000G012082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269592010455 : Int) * 1099511627776 = (1269592010455 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P03LogY * q11EdgeS000G012082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P03LogY) * q11EdgeS000G012082P03LogP6) / ((1 : Rat) - (q11EdgeS000G012082P03LogY ^ 2))))) + ((q11EdgeS000G012082P03LogUp - q11EdgeS000G012082P03LogDown) / q11EdgeS000G012082P03LogDown)) + ((q11EdgeS000G012082P03LogK : Rat) * L2.hi))) = q11EdgeS000G012082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P03LogValue : QI := ⟨((634796005225 : Rat) / 549755813888), ((1269592010455 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P03LogValue_exact : logI q11EdgeS000G012082P03LogArgument = q11EdgeS000G012082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P03LogArgument q11EdgeS000G012082P03LogK q11EdgeS000G012082P03LogPositive q11EdgeS000G012082P03LogValue q11EdgeS000G012082P03LogK_exact q11EdgeS000G012082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03LogArgument = N3.frac (309923255778775286611565165495794523428321) (97674204632362213645810998133499626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97674204632362213645810998133499626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97674204632362213645810998133499626562499 rfl
  have hInt7 : (0 : Int) * 97674204632362213645810998133499626562500 < (309923255778775286611565165495794523428321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309923255778775286611565165495794523428320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P03LogPositive.lo = N3.frac (634796005225) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G012082P03LogPositive.hi = N3.frac (1269592010455) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P03LogValue.lo = N3.frac (634796005225) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G012082P03LogValue.hi = N3.frac (1269592010455) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (634796005225 : Int) * 549755813888 = (634796005225 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G012082P03LogPositive.lo = q11EdgeS000G012082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269592010455 : Int) * 1099511627776 = (1269592010455 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P03LogPositive.hi = q11EdgeS000G012082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P03AtanMagnitude : Rat := ((556665231533886090639 : Rat) / 6861179206250000000)
def q11EdgeS000G012082P03AtanReduced : Rat := ((6861179206250000000 : Rat) / 556665231533886090639)
def q11EdgeS000G012082P03AtanRatio : Rat := ((6861179206250000000 : Rat) / 556665231533886090639)
def q11EdgeS000G012082P03AtanDown : Rat := ((13552034311 : Rat) / 1099511627776)
def q11EdgeS000G012082P03AtanUp : Rat := ((1694004289 : Rat) / 137438953472)
def q11EdgeS000G012082P03AtanIndex : Nat := 0
theorem q11EdgeS000G012082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P03AtanArgument = q11EdgeS000G012082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P03AtanArgument = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6861179206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6861179206249999999 rfl
  have hInt5 : (0 : Int) * 6861179206250000000 ≤ (556665231533886090639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556665231533886090639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P03AtanMagnitude = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hInt8 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556665231533886090639 : Int) * 6861179206250000000 = (556665231533886090639 : Int) * 6861179206250000000 := rfl
  have hBridge11 : q11EdgeS000G012082P03AtanArgument = q11EdgeS000G012082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P03AtanMagnitude = q11EdgeS000G012082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P03AtanMagnitude = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6861179206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6861179206249999999 rfl
  have hInt5 : (1 : Int) * 6861179206250000000 < (556665231533886090639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549804052327636090638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6861179206250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6861179206250000000 * (556665231533886090639 : Int) = (6861179206250000000 : Int) * 1 * (556665231533886090639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P03AtanMagnitude) = N3.frac (6861179206250000000) (556665231533886090639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P03AtanReduced = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hInt14 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6861179206250000000 : Int) * 556665231533886090639 = (6861179206250000000 : Int) * 556665231533886090639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P03AtanMagnitude) = q11EdgeS000G012082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P03AtanIndex_exact : atIdx q11EdgeS000G012082P03AtanReduced = q11EdgeS000G012082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P03AtanReduced = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (556665231533886090639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556665231533886090638 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6861179206250000000 : Int) * 8 < (1 : Int) * 556665231533886090639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 501775797883886090638 rfl
  have hBridge13 : q11EdgeS000G012082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P03AtanIndex]
theorem q11EdgeS000G012082P03AtanRatio_exact : (q11EdgeS000G012082P03AtanReduced - (q11EdgeS000G012082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P03AtanReduced * ((q11EdgeS000G012082P03AtanIndex : Rat) / 4)) = q11EdgeS000G012082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P03AtanReduced = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6861179206250000000 : Int) * 1 - (0 : Int) * 556665231533886090639) * (556665231533886090639 : Int) = (6861179206250000000 : Int) * 556665231533886090639 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P03AtanReduced - ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (6861179206250000000) (556665231533886090639) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6861179206250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 556665231533886090639 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P03AtanReduced * ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P03AtanReduced * ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6861179206250000000 : Int) * 1 * (556665231533886090639 : Int) = (6861179206250000000 : Int) * 556665231533886090639 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P03AtanReduced - ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P03AtanReduced * ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6861179206250000000) (556665231533886090639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P03AtanRatio = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hInt35 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (556665231533886090639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6861179206250000000 : Int) * 556665231533886090639 = (6861179206250000000 : Int) * 556665231533886090639 := rfl
  have hBridge38 : ((q11EdgeS000G012082P03AtanReduced - ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P03AtanReduced * ((q11EdgeS000G012082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P03AtanDown_exact : rdn q11EdgeS000G012082P03AtanRatio = q11EdgeS000G012082P03AtanDown := by
  have hBridge1 : q11EdgeS000G012082P03AtanRatio = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hInt2 : 0 < (556665231533886090639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13552034311 : Int) * 556665231533886090639 ≤ (6861179206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38797673294616085271 rfl
  have hInt4 : (6861179206250000000 : Int) * 1099511627776 < ((13552034311 : Int)+1) * 556665231533886090639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 517867558239270005367 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P03AtanRatio) = N3.frac (13552034311) 1099511627776 := root129_rdn_cert (13552034311 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13552034311 : Int) * 1099511627776 = (13552034311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P03AtanRatio) = q11EdgeS000G012082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P03AtanUp_exact : rup q11EdgeS000G012082P03AtanRatio = q11EdgeS000G012082P03AtanUp := by
  have hBridge1 : q11EdgeS000G012082P03AtanRatio = N3.frac (6861179206250000000) (556665231533886090639) := rfl
  have hInt2 : 0 < (556665231533886090639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13552034312 : Int)-1) * 556665231533886090639 < (6861179206250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38797673294616085270 rfl
  have hInt4 : (6861179206250000000 : Int) * 1099511627776 ≤ (13552034312 : Int) * 556665231533886090639 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 517867558239270005368 rfl
  have hBridge5 : (rup q11EdgeS000G012082P03AtanRatio) = N3.frac (13552034312) 1099511627776 := root129_rup_cert (13552034312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P03AtanUp = N3.frac (1694004289) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13552034312 : Int) * 137438953472 = (1694004289 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P03AtanRatio) = q11EdgeS000G012082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P03AtanH0 : Rat := ((8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G012082P03AtanH1 : Rat := ((2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G012082P03AtanH2 : Rat := ((1224292165701987560748147679660092517625050603130673332641159423569209452693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G012082P03AtanH3 : Rat := ((144671568029670656855963934947843054587734665467615 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G012082P03AtanH4 : Rat := ((13296531097055222230565447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G012082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P03AtanP1 : Rat := ((183657633966521244721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G012082P03AtanP2 : Rat := ((33730126514180698033508527283031170367841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G012082P03AtanP3 : Rat := ((6194795228985851798204663926976724571340292426120094749417361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G012082P03AtanP4 : Rat := ((1137721434662635727258179924888237972674329427596448574367443560203837343247001281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G012082P03AtanP5 : Rat := ((208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G012082P03AtanP6 : Rat := ((38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G012082P03AtanH6_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 6 0 = q11EdgeS000G012082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P03AtanH5_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 5 1 = q11EdgeS000G012082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-183657633966521244721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH6)) = q11EdgeS000G012082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 5 0 q11EdgeS000G012082P03AtanH6 q11EdgeS000G012082P03AtanH5 q11EdgeS000G012082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c7a9c373e70c88aa : q11EdgeS000G012082P03AtanH4 = N3.frac (13296531097055222230565447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanH4_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 4 2 = q11EdgeS000G012082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH4 = N3.frac (13296531097055222230565447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7a9c373e70c88aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-183657633966521244721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-183657633966521244721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH5) = N3.frac (-183657633966521244721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-183657633966521244721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296531097055222230565447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH5)) = N3.frac (13296531097055222230565447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296531097055222230565447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296531097055222230565447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH5)) = q11EdgeS000G012082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 4 1 q11EdgeS000G012082P03AtanH5 q11EdgeS000G012082P03AtanH4 q11EdgeS000G012082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_af57550e43712ffb : q11EdgeS000G012082P03AtanH3 = N3.frac (144671568029670656855963934947843054587734665467615) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanH3_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 3 3 = q11EdgeS000G012082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH3 = N3.frac (144671568029670656855963934947843054587734665467615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af57550e43712ffb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH4 = N3.frac (13296531097055222230565447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c7a9c373e70c88aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-183657633966521244721 : Int) * (13296531097055222230565447 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2442009441247435171551927295566336886093755287 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH4) = N3.frac (-2442009441247435171551927295566336886093755287) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2442009441247435171551927295566336886093755287 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144671568029670656855963934947843054587734665467615 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH4)) = N3.frac (144671568029670656855963934947843054587734665467615) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144671568029670656855963934947843054587734665467615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144671568029670656855963934947843054587734665467615 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH4)) = q11EdgeS000G012082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 3 2 q11EdgeS000G012082P03AtanH4 q11EdgeS000G012082P03AtanH3 q11EdgeS000G012082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a7b56eb5af7f380e : q11EdgeS000G012082P03AtanH2 = N3.frac (1224292165701987560748147679660092517625050603130673332641159423569209452693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanH2_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 2 4 = q11EdgeS000G012082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH2 = N3.frac (1224292165701987560748147679660092517625050603130673332641159423569209452693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7b56eb5af7f380e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH3 = N3.frac (144671568029670656855963934947843054587734665467615) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_af57550e43712ffb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-183657633966521244721 : Int) * (144671568029670656855963934947843054587734665467615 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-26570037886555930615497670950002768679147480826121067422734785315210415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH3) = N3.frac (-26570037886555930615497670950002768679147480826121067422734785315210415) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-26570037886555930615497670950002768679147480826121067422734785315210415 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224292165701987560748147679660092517625050603130673332641159423569209452693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH3)) = N3.frac (1224292165701987560748147679660092517625050603130673332641159423569209452693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224292165701987560748147679660092517625050603130673332641159423569209452693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224292165701987560748147679660092517625050603130673332641159423569209452693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH3)) = q11EdgeS000G012082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 2 3 q11EdgeS000G012082P03AtanH3 q11EdgeS000G012082P03AtanH2 q11EdgeS000G012082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e2b4d4c97d4af742 : q11EdgeS000G012082P03AtanH1 = N3.frac (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanH1_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 1 5 = q11EdgeS000G012082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH1 = N3.frac (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2b4d4c97d4af742
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH2 = N3.frac (1224292165701987560748147679660092517625050603130673332641159423569209452693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a7b56eb5af7f380e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183657633966521244721 : Int) * (1224292165701987560748147679660092517625050603130673332641159423569209452693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-224850602436575206698902313938773133688228169601184393677567146987540104267533040375797525483653 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH2) = N3.frac (-224850602436575206698902313938773133688228169601184393677567146987540104267533040375797525483653) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-224850602436575206698902313938773133688228169601184393677567146987540104267533040375797525483653 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH2)) = N3.frac (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH2)) = q11EdgeS000G012082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 1 4 q11EdgeS000G012082P03AtanH2 q11EdgeS000G012082P03AtanH1 q11EdgeS000G012082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2df27aa2629c9554 : q11EdgeS000G012082P03AtanH0 = N3.frac (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanH0_exact : hsum (-q11EdgeS000G012082P03AtanDown ^ 2) 0 6 = q11EdgeS000G012082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge8 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (-183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P03AtanH0 = N3.frac (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2df27aa2629c9554
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P03AtanH1 = N3.frac (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e2b4d4c97d4af742
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-183657633966521244721 : Int) * (2466840175886214569959551168311893919232435495152332764895155489887676243172372302236145412886261627 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-453054030076819282574198748736738172772623763030305005719964375872983191840443679052673428890202184773532951928498621067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH1) = N3.frac (-453054030076819282574198748736738172772623763030305005719964375872983191840443679052673428890202184773532951928498621067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-453054030076819282574198748736738172772623763030305005719964375872983191840443679052673428890202184773532951928498621067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH1)) = N3.frac (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P03AtanDown ^ 2)) * q11EdgeS000G012082P03AtanH1)) = q11EdgeS000G012082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P03AtanDown ^ 2) 0 5 q11EdgeS000G012082P03AtanH1 q11EdgeS000G012082P03AtanH0 q11EdgeS000G012082P03AtanH1_exact hBridge33
theorem q11EdgeS000G012082P03AtanP0_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b860765ec314d94e : q11EdgeS000G012082P03AtanP1 = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP1_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP1 = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b860765ec314d94e
  have hBridge2 : q11EdgeS000G012082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP0 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183657633966521244721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (183657633966521244721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP0 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 0 q11EdgeS000G012082P03AtanP0 q11EdgeS000G012082P03AtanP1 q11EdgeS000G012082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dde5f690f2d30992 : q11EdgeS000G012082P03AtanP2 = N3.frac (33730126514180698033508527283031170367841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP2_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP2 = N3.frac (33730126514180698033508527283031170367841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde5f690f2d30992
  have hBridge2 : q11EdgeS000G012082P03AtanP1 = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b860765ec314d94e
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183657633966521244721 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33730126514180698033508527283031170367841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP1 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (33730126514180698033508527283031170367841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33730126514180698033508527283031170367841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33730126514180698033508527283031170367841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP1 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 1 q11EdgeS000G012082P03AtanP1 q11EdgeS000G012082P03AtanP2 q11EdgeS000G012082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_041a8c38380f033f : q11EdgeS000G012082P03AtanP3 = N3.frac (6194795228985851798204663926976724571340292426120094749417361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP3_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP3 = N3.frac (6194795228985851798204663926976724571340292426120094749417361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041a8c38380f033f
  have hBridge2 : q11EdgeS000G012082P03AtanP2 = N3.frac (33730126514180698033508527283031170367841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dde5f690f2d30992
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33730126514180698033508527283031170367841 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6194795228985851798204663926976724571340292426120094749417361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP2 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (6194795228985851798204663926976724571340292426120094749417361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6194795228985851798204663926976724571340292426120094749417361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6194795228985851798204663926976724571340292426120094749417361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP2 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 2 q11EdgeS000G012082P03AtanP2 q11EdgeS000G012082P03AtanP3 q11EdgeS000G012082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1c7b164390ad45b3 : q11EdgeS000G012082P03AtanP4 = N3.frac (1137721434662635727258179924888237972674329427596448574367443560203837343247001281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP4_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP4 = N3.frac (1137721434662635727258179924888237972674329427596448574367443560203837343247001281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c7b164390ad45b3
  have hBridge2 : q11EdgeS000G012082P03AtanP3 = N3.frac (6194795228985851798204663926976724571340292426120094749417361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_041a8c38380f033f
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6194795228985851798204663926976724571340292426120094749417361 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1137721434662635727258179924888237972674329427596448574367443560203837343247001281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP3 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (1137721434662635727258179924888237972674329427596448574367443560203837343247001281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1137721434662635727258179924888237972674329427596448574367443560203837343247001281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1137721434662635727258179924888237972674329427596448574367443560203837343247001281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP3 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 3 q11EdgeS000G012082P03AtanP3 q11EdgeS000G012082P03AtanP4 q11EdgeS000G012082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c0216fcd26b87112 : q11EdgeS000G012082P03AtanP5 = N3.frac (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP5_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP5 = N3.frac (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0216fcd26b87112
  have hBridge2 : q11EdgeS000G012082P03AtanP4 = N3.frac (1137721434662635727258179924888237972674329427596448574367443560203837343247001281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1c7b164390ad45b3
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1137721434662635727258179924888237972674329427596448574367443560203837343247001281 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP4 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP4 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 4 q11EdgeS000G012082P03AtanP4 q11EdgeS000G012082P03AtanP5 q11EdgeS000G012082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_bb7352b68f53abd8 : q11EdgeS000G012082P03AtanP6 = N3.frac (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanP6_exact : (q11EdgeS000G012082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P03AtanP6 = N3.frac (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb7352b68f53abd8
  have hBridge2 : q11EdgeS000G012082P03AtanP5 = N3.frac (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c0216fcd26b87112
  have hBridge3 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13552034311 : Int) * (13552034311 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183657633966521244721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P03AtanDown ^ 2) = (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanDown) := pow_two q11EdgeS000G012082P03AtanDown
  have hBridge10 : (q11EdgeS000G012082P03AtanDown ^ 2) = N3.frac (183657633966521244721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208951226803135768385363462713272705134040074696259087899068079904817249004681359092141274862801487601 : Int) * (183657633966521244721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P03AtanP5 * (q11EdgeS000G012082P03AtanDown ^ 2)) = N3.frac (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P03AtanP5 * (q11EdgeS000G012082P03AtanDown ^ 2)) = q11EdgeS000G012082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P03AtanDown ^ 2) 5 q11EdgeS000G012082P03AtanP5 q11EdgeS000G012082P03AtanP6 q11EdgeS000G012082P03AtanP5_exact hBridge19
def q11EdgeS000G012082P03AtanSeries : QI := ⟨((1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Rat) / (45045 * 2 ^ 520)), ((1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082P03AtanShifted : QI := ⟨((1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Rat) / (45045 * 2 ^ 520)), ((1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G012082P03AtanPositive : QI := ⟨((4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G012082P03AtanValue : QI := ⟨((856778739035 : Rat) / 549755813888), ((214194684759 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_94f227142c03fa4b : q11EdgeS000G012082P03AtanSeries.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8c890d7e7d6e864 : q11EdgeS000G012082P03AtanSeries.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanSeries_exact : atser q11EdgeS000G012082P03AtanRatio = q11EdgeS000G012082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P03AtanRatio q11EdgeS000G012082P03AtanDown q11EdgeS000G012082P03AtanUp q11EdgeS000G012082P03AtanH0 q11EdgeS000G012082P03AtanP6 q11EdgeS000G012082P03AtanSeries
    q11EdgeS000G012082P03AtanDown_exact q11EdgeS000G012082P03AtanUp_exact q11EdgeS000G012082P03AtanH0_exact q11EdgeS000G012082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03AtanDown = N3.frac (13552034311) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P03AtanUp = N3.frac (1694004289) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G012082P03AtanH0 = N3.frac (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2df27aa2629c9554
  have hBridge7 : q11EdgeS000G012082P03AtanP6 = N3.frac (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_bb7352b68f53abd8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13552034311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13552034311 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13552034311 : Int) * (8947042773541061443875185732241699406379657948390229166952514706037471027096514295712668475686787383740630957933641565926773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (121250630649013067654755717844837169300205456809028252887693426603951886210880372444000083379875411913814954266705508162615396209508403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) = N3.frac (121250630649013067654755717844837169300205456809028252887693426603951886210880372444000083379875411913814954266705508162615396209508403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13552034311 : Int) * (38375487929065872015038845892381677088051754739525358181205936099689030655294839042121320988626876471253190730248968204321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) = N3.frac (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat)) = N3.frac (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((121250630649013067654755717844837169300205456809028252887693426603951886210880372444000083379875411913814954266705508162615396209508403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) - ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat))) = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((121250630649013067654755717844837169300205456809028252887693426603951886210880372444000083379875411913814954266705508162615396209508403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (520065929116067031726941147531397901404999948373804521926267401379859259870886472520050516262515870715181845944561162677306250457831 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1905579234469934392260246876236578344038751280857312310722227741713887103906224927478187967105425943809287616860999025527166294942045578392758037168891900344479 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) + ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat))) = N3.frac (1905579234469934392260246876236578344038751280857312310722227741713887103906224927478187967105425943809287616860999025527166294942045578392758037168891900344479) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1694004289 : Int) * 1099511627776 - (13552034311 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G012082P03AtanUp - q11EdgeS000G012082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1905579234469934392260246876236578344038751280857312310722227741713887103906224927478187967105425943809287616860999025527166294942045578392758037168891900344479 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) + ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P03AtanUp - q11EdgeS000G012082P03AtanDown)) = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P03AtanSeries.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f227142c03fa4b
  have hBridge52 : q11EdgeS000G012082P03AtanSeries.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c890d7e7d6e864
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) - ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat))) = q11EdgeS000G012082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanH0) + ((q11EdgeS000G012082P03AtanDown * q11EdgeS000G012082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P03AtanUp - q11EdgeS000G012082P03AtanDown)) = q11EdgeS000G012082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1369e9b663f6145e : q11EdgeS000G012082P03AtanShifted.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_704df665922b8c90 : q11EdgeS000G012082P03AtanShifted.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanShifted_exact : atanS q11EdgeS000G012082P03AtanReduced = q11EdgeS000G012082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P03AtanReduced q11EdgeS000G012082P03AtanRatio q11EdgeS000G012082P03AtanIndex q11EdgeS000G012082P03AtanSeries q11EdgeS000G012082P03AtanShifted
    q11EdgeS000G012082P03AtanIndex_exact q11EdgeS000G012082P03AtanRatio_exact q11EdgeS000G012082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03AtanSeries.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_94f227142c03fa4b
  have hBridge5 : q11EdgeS000G012082P03AtanSeries.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c890d7e7d6e864
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P03AtanSeries.lo) = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P03AtanSeries.hi) = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P03AtanShifted.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1369e9b663f6145e
  have hBridge17 : q11EdgeS000G012082P03AtanShifted.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_704df665922b8c90
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P03AtanSeries.lo) = q11EdgeS000G012082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P03AtanSeries.hi) = q11EdgeS000G012082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_27a9b35dd11ea91c : q11EdgeS000G012082P03AtanPositive.lo = N3.frac (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9391e8b11ddc889 : q11EdgeS000G012082P03AtanPositive.hi = N3.frac (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G012082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P03AtanPositive_exact : atanP q11EdgeS000G012082P03AtanMagnitude = q11EdgeS000G012082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P03AtanMagnitude q11EdgeS000G012082P03AtanReduced q11EdgeS000G012082P03AtanShifted q11EdgeS000G012082P03AtanPositive
    q11EdgeS000G012082P03AtanReduced_exact q11EdgeS000G012082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03AtanMagnitude = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6861179206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6861179206249999999 rfl
  have hInt7 : (1 : Int) * 6861179206250000000 < (556665231533886090639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549804052327636090638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P03AtanShifted.lo = N3.frac (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1369e9b663f6145e
  have hBridge24 : q11EdgeS000G012082P03AtanShifted.hi = N3.frac (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_704df665922b8c90
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1905579234610553555709230746299162391254784457099757914058571367204337829152549797453324309463745132221782612701893429639530056270371032457231577980513741322399 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P03AtanShifted.hi) = N3.frac (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1905579234469934392260243272179689569694221413155159918134771005064244873440887978445096404680755038566033052910921326292182238731853182583900683436576227575649 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P03AtanShifted.lo) = N3.frac (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P03AtanPositive.lo = N3.frac (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a9b35dd11ea91c
  have hBridge46 : q11EdgeS000G012082P03AtanPositive.hi = N3.frac (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9391e8b11ddc889
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P03AtanShifted.hi) = q11EdgeS000G012082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P03AtanShifted.lo) = q11EdgeS000G012082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P03AtanValue_exact : atanI q11EdgeS000G012082P03AtanArgument = q11EdgeS000G012082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P03AtanArgument q11EdgeS000G012082P03AtanMagnitude q11EdgeS000G012082P03AtanPositive q11EdgeS000G012082P03AtanValue
    q11EdgeS000G012082P03AtanMagnitude_exact q11EdgeS000G012082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03AtanArgument = N3.frac (556665231533886090639) (6861179206250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6861179206250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6861179206249999999 rfl
  have hInt7 : (0 : Int) * 6861179206250000000 ≤ (556665231533886090639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556665231533886090639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P03AtanPositive.lo = N3.frac (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27a9b35dd11ea91c
  have hBridge10 : q11EdgeS000G012082P03AtanPositive.hi = N3.frac (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9391e8b11ddc889
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1713557478070 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1205091574460590495778297474358350157825063030442099670125652024931028565561899744980814274442028873225252170707065249396322129628482186547873786944593475520112748749737951232 rfl
  have hInt13 : (4595928556213596090940935607395681727075149249380399328414513035631681904249405429905011970380589020967543674130885212585515499916623485265326707269324640185920513762103030557 : Int) * 1099511627776 < ((1713557478070 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1743906024193043714916585123513633918406909788838097398719845168586778371619071561513523751734378181951981643023453618575881696793705964053869883560675362879887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P03AtanPositive.lo) = N3.frac (1713557478070) 1099511627776 := root129_rdn_cert (1713557478070 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1713557478072 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1205091590672951828345284028396201735235310201260640907421143833021334480412378013908822346650741842639566734592973077448452059847843665049785823088878282425878453218101428223 rfl
  have hInt17 : (4595928556216278188647197232697442040263491579315113672240874780414653876450315918707078008255256353346415616790739341507400582131076056905322974481573549264482172483281718499 : Int) * 1099511627776 ≤ (1713557478072 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1743906007980682382349598569475782340996662618019556161424353360496472456768593292585515679525665212537667079137545790523751766574344485551957847416390555974121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G012082P03AtanPositive.hi) = N3.frac (1713557478072) 1099511627776 := root129_rup_cert (1713557478072 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P03AtanValue.lo = N3.frac (856778739035) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P03AtanValue.hi = N3.frac (214194684759) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713557478070 : Int) * 549755813888 = (856778739035 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P03AtanPositive.lo) = q11EdgeS000G012082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713557478072 : Int) * 137438953472 = (214194684759 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P03AtanPositive.hi) = q11EdgeS000G012082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P03 : EV := ⟨⟨((-790116184761 : Rat) / 1099511627776), ((-197529046189 : Rat) / 274877906944)⟩, ⟨((634796005225 : Rat) / 1099511627776), ((1269592010455 : Rat) / 2199023255552)⟩, ⟨((856778739035 : Rat) / 549755813888), ((214194684759 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G012082P03AtU_exact : edge q11EdgeS000G012082P03U q11EdgeS000G012082Y = q11EdgeS000G012082P03 := by
  refine q11Edge082_exact q11EdgeS000G012082P03U q11EdgeS000G012082Y q11EdgeS000G012082P03LogArgument q11EdgeS000G012082P03AtanArgument q11EdgeS000G012082P03LogValue q11EdgeS000G012082P03AtanValue q11EdgeS000G012082P03
    q11EdgeS000G012082P03LogArgument_exact q11EdgeS000G012082P03AtanArgument_exact q11EdgeS000G012082P03LogValue_exact q11EdgeS000G012082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P03U = N3.frac (556665231533886090639) (312528726091478211250) := rfl
  have hBridge5 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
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
  have hInt17 : 0 < (312528726091478211250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312528726091478211249 rfl
  have hInt18 : (0 : Int) * 312528726091478211250 ≤ (556665231533886090639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 556665231533886090639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P03LogValue.lo = N3.frac (634796005225) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G012082P03LogValue.hi = N3.frac (1269592010455) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (634796005225 : Int) * (1099511627776 : Int) = (634796005225 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) = N3.frac (634796005225) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269592010455 : Int) * (2199023255552 : Int) = (1269592010455 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) = N3.frac (1269592010455) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P03AtanValue.lo = N3.frac (856778739035) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P03AtanValue.hi = N3.frac (214194684759) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((634796005225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-464715622551 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) - (1 : Rat)) = N3.frac (-464715622551) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (556665231533886090639 : Int) * (-464715622551 : Int) * (343628968351600850333524295680000 : Int) = (-258691029624766431263622498400089 : Int) * 312528726091478211250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) - (1 : Rat))) = N3.frac (-258691029624766431263622498400089) (343628968351600850333524295680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (856778739035 : Int) * (2147681052197505314584526848 : Int) = (73481405857800464887109375 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.lo) = N3.frac (73481405857800464887109375) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (343628968351600850333524295680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (26432997565507757717963407360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258691029624766431263622498400089 : Int) * 2147681052197505314584526848 + (73481405857800464887109375 : Int) * 343628968351600850333524295680000) * (26432997565507757717963407360000 : Int) = (-18994923437501412067821922953853 : Int) * 343628968351600850333524295680000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.lo)) = N3.frac (-18994923437501412067821922953853) (26432997565507757717963407360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269592010455 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929431245097 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929431245097) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312528726091478211250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (556665231533886090639 : Int) * (-929431245097 : Int) * (687257936703201700667048591360000 : Int) = (-517382059246749536369575566346983 : Int) * 312528726091478211250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) - (1 : Rat))) = N3.frac (-517382059246749536369575566346983) (687257936703201700667048591360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (214194684759 : Int) * (536920263049376328646131712 : Int) = (18370351464471557406796875 : Int) * 250022980873182569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.hi) = N3.frac (18370351464471557406796875) (536920263049376328646131712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-517382059246749536369575566346983 : Int) * 536920263049376328646131712 + (18370351464471557406796875 : Int) * 687257936703201700667048591360000) * (687257936703201700667048591360000 : Int) = (-493868009372225942888875566346983 : Int) * 687257936703201700667048591360000 * 536920263049376328646131712 := rfl
  have hBridge77 : ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.hi)) = N3.frac (-493868009372225942888875566346983) (687257936703201700667048591360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (26432997565507757717963407360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-790116184761 : Int) * 26432997565507757717963407360000 ≤ (-18994923437501412067821922953853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8119712875786680401497079939072 rfl
  have hInt80 : (-18994923437501412067821922953853 : Int) * 1099511627776 < ((-790116184761 : Int)+1) * 26432997565507757717963407360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18313284689721077316466327420927 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.lo))) = N3.frac (-790116184761) 1099511627776 := root129_rdn_cert (-790116184761 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687257936703201700667048591360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-790116184756 : Int)-1) * 687257936703201700667048591360000 < (-493868009372225942888875566346983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 552556047478389116409189542920191 rfl
  have hInt84 : (-493868009372225942888875566346983 : Int) * 1099511627776 ≤ (-790116184756 : Int) * 687257936703201700667048591360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134701889224812584257859048439808 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.hi))) = N3.frac (-790116184756) 1099511627776 := root129_rup_cert (-790116184756 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P03.g.lo = N3.frac (-790116184761) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-790116184761 : Int) * 1099511627776 = (-790116184761 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.lo))) = q11EdgeS000G012082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P03.g.hi = N3.frac (-197529046189) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-790116184756 : Int) * 274877906944 = (-197529046189 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P03AtanValue.hi))) = q11EdgeS000G012082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P03.l.lo = N3.frac (634796005225) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (634796005225 : Int) * 1099511627776 = (634796005225 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.lo) = q11EdgeS000G012082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P03.l.hi = N3.frac (1269592010455) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269592010455 : Int) * 2199023255552 = (1269592010455 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P03LogValue.hi) = q11EdgeS000G012082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P03.a.lo = N3.frac (856778739035) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856778739035 : Int) * 549755813888 = (856778739035 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P03AtanValue.lo = q11EdgeS000G012082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P03.a.hi = N3.frac (214194684759) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214194684759 : Int) * 137438953472 = (214194684759 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G012082P03AtanValue.hi = q11EdgeS000G012082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P03_exact : edge (q11EdgeS000G012082X - pinnedEdge 3) q11EdgeS000G012082Y = q11EdgeS000G012082P03 := by
  rw [q11EdgeS000G012082P03U_exact]
  exact q11EdgeS000G012082P03AtU_exact

end Li2Lean.P0.Q11Data
end
