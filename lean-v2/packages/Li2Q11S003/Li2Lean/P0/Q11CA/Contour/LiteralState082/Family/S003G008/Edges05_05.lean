/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G008.Coordinates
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
def q11EdgeS003G008082P05U : Rat := ((15211396941984157 : Rat) / 10100081016402500)
def q11EdgeS003G008082P05LogArgument : Rat := ((236634945507768465540496039000649 : Rat) / 102011636537894157474042006250000)
def q11EdgeS003G008082P05AtanArgument : Rat := ((15211396941984157 : Rat) / 2290927450000000)
theorem q11EdgeS003G008082P05U_exact : q11EdgeS003G008082X - pinnedEdge 5 = q11EdgeS003G008082P05U := by
  have hBridge1 : q11EdgeS003G008082X = N3.frac (48097935662672689) (20200162032805000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (20200162032805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((48097935662672689 : Int) * 32 - (28 : Int) * 20200162032805000) * (10100081016402500 : Int) = (15211396941984157 : Int) * 20200162032805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G008082X - pinnedEdge 5) = N3.frac (15211396941984157) (10100081016402500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G008082P05U = N3.frac (15211396941984157) (10100081016402500) := rfl
  have hInt9 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15211396941984157 : Int) * 10100081016402500 = (15211396941984157 : Int) * 10100081016402500 := rfl
  have hBridge12 : (q11EdgeS003G008082X - pinnedEdge 5) = q11EdgeS003G008082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G008082P05LogArgument_exact : q11EdgeS003G008082P05U ^ 2 + q11EdgeS003G008082Y ^ 2 = q11EdgeS003G008082P05LogArgument := by
  have hBridge1 : q11EdgeS003G008082P05U = N3.frac (15211396941984157) (10100081016402500) := rfl
  have hInt2 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (15211396941984157 : Int) * (15211396941984157 : Int) * (102011636537894157474042006250000 : Int) = (231386596926604963040496039000649 : Int) * 10100081016402500 * 10100081016402500 := rfl
  have hBridge6 : (q11EdgeS003G008082P05U * q11EdgeS003G008082P05U) = N3.frac (231386596926604963040496039000649) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05U ^ 2) = (q11EdgeS003G008082P05U * q11EdgeS003G008082P05U) := pow_two q11EdgeS003G008082P05U
  have hBridge8 : (q11EdgeS003G008082P05U ^ 2) = N3.frac (231386596926604963040496039000649) (102011636537894157474042006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt10 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916370980000 : Int) * (916370980000 : Int) * (16321861846063065195846721 : Int) = (839735772986160400000000 : Int) * 4040032406561 * 4040032406561 := rfl
  have hBridge14 : (q11EdgeS003G008082Y * q11EdgeS003G008082Y) = N3.frac (839735772986160400000000) (16321861846063065195846721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G008082Y ^ 2) = (q11EdgeS003G008082Y * q11EdgeS003G008082Y) := pow_two q11EdgeS003G008082Y
  have hBridge16 : (q11EdgeS003G008082Y ^ 2) = N3.frac (839735772986160400000000) (16321861846063065195846721) := hBridge15.trans hBridge14
  have hInt17 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16321861846063065195846721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((231386596926604963040496039000649 : Int) * 16321861846063065195846721 + (839735772986160400000000 : Int) * 102011636537894157474042006250000) * (102011636537894157474042006250000 : Int) = (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 * 16321861846063065195846721 := rfl
  have hBridge21 : ((q11EdgeS003G008082P05U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G008082P05LogArgument = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := rfl
  have hInt23 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 = (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 := rfl
  have hBridge26 : ((q11EdgeS003G008082P05U ^ 2) + (q11EdgeS003G008082Y ^ 2)) = q11EdgeS003G008082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G008082P05AtanArgument_exact : q11EdgeS003G008082P05U / q11EdgeS003G008082Y = q11EdgeS003G008082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G008082P05U = N3.frac (15211396941984157) (10100081016402500) := rfl
  have hBridge2 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
  have hInt3 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916370980000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (15211396941984157 : Int) * 4040032406561 * (2290927450000000 : Int) = (15211396941984157 : Int) * 10100081016402500 * (916370980000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G008082P05U / q11EdgeS003G008082Y) = N3.frac (15211396941984157) (2290927450000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G008082P05AtanArgument = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hInt10 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15211396941984157 : Int) * 2290927450000000 = (15211396941984157 : Int) * 2290927450000000 := rfl
  have hBridge13 : (q11EdgeS003G008082P05U / q11EdgeS003G008082Y) = q11EdgeS003G008082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G008082P05LogK : Int := 1
def q11EdgeS003G008082P05LogDown : Rat := ((1275260759233 : Rat) / 1099511627776)
def q11EdgeS003G008082P05LogUp : Rat := ((637630379617 : Rat) / 549755813888)
def q11EdgeS003G008082P05LogY : Rat := ((175749131457 : Rat) / 2374772387009)
theorem q11EdgeS003G008082P05LogK_exact : logRed q11EdgeS003G008082P05LogArgument = q11EdgeS003G008082P05LogK := by
  have hBridge1 : q11EdgeS003G008082P05LogArgument = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := rfl
  have hInt2 : (102011636537894157474042006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-28836726549620056055648989048151 : Int) * 236634945507768465540496039000649 + (66892145320665850100140882444445 : Int) * 102011636537894157474042006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G008082P05LogArgument.num = (236634945507768465540496039000649 : Int) ∧ q11EdgeS003G008082P05LogArgument.den = (102011636537894157474042006250000 : Nat) := N3.canonical hInt2 (-28836726549620056055648989048151) (66892145320665850100140882444445) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 107 ≤ 236634945507768465540496039000649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (236634945507768465540496039000649 : Nat) < 2 ^ (107 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 236634945507768465540496039000649 = 107 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 106 ≤ 102011636537894157474042006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102011636537894157474042006250000 : Nat) < 2 ^ (106 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102011636537894157474042006250000 = 106 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204023273075788314948084012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (236634945507768465540496039000649 : Int) * 1 * (204023273075788314948084012500000 : Int) = (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G008082P05LogArgument / pow2z (1 : Int)) = N3.frac (236634945507768465540496039000649) (204023273075788314948084012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (204023273075788314948084012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204023273075788314948084012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (236634945507768465540496039000649 : Int) * 3 ≤ (4 : Int) * 204023273075788314948084012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106188255779847863170847932998053 rfl
  have hBridge42 : (q11EdgeS003G008082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (204023273075788314948084012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204023273075788314948084012499999 rfl
  have hInt45 : (2 : Int) * 204023273075788314948084012500000 ≤ (236634945507768465540496039000649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 301858290371728766725320092001947 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G008082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (107 : Int) - 106 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G008082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G008082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 236634945507768465540496039000649 : Int) - (Nat.log2 102011636537894157474042006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G008082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G008082P05LogDown_exact : rdn (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK) = q11EdgeS003G008082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogArgument = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := rfl
  have hInt10 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204023273075788314948084012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236634945507768465540496039000649 : Int) * 1 * (204023273075788314948084012500000 : Int) = (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK) = N3.frac (236634945507768465540496039000649) (204023273075788314948084012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204023273075788314948084012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1275260759233 : Int) * 204023273075788314948084012500000 ≤ (236634945507768465540496039000649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100070729069222728664899897926624 rfl
  have hInt18 : (236634945507768465540496039000649 : Int) * 1099511627776 < ((1275260759233 : Int)+1) * 204023273075788314948084012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103952544006565586283184114573375 rfl
  have hBridge19 : (rdn (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK)) = N3.frac (1275260759233) 1099511627776 := root129_rdn_cert (1275260759233 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P05LogDown = N3.frac (1275260759233) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275260759233 : Int) * 1099511627776 = (1275260759233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK)) = q11EdgeS003G008082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P05LogUp_exact : rup (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK) = q11EdgeS003G008082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G008082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G008082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G008082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogArgument = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := rfl
  have hInt10 : (102011636537894157474042006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (204023273075788314948084012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236634945507768465540496039000649 : Int) * 1 * (204023273075788314948084012500000 : Int) = (236634945507768465540496039000649 : Int) * 102011636537894157474042006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK) = N3.frac (236634945507768465540496039000649) (204023273075788314948084012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (204023273075788314948084012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1275260759234 : Int)-1) * 204023273075788314948084012500000 < (236634945507768465540496039000649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100070729069222728664899897926623 rfl
  have hInt18 : (236634945507768465540496039000649 : Int) * 1099511627776 ≤ (1275260759234 : Int) * 204023273075788314948084012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103952544006565586283184114573376 rfl
  have hBridge19 : (rup (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK)) = N3.frac (1275260759234) 1099511627776 := root129_rup_cert (1275260759234 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G008082P05LogUp = N3.frac (637630379617) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1275260759234 : Int) * 549755813888 = (637630379617 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G008082P05LogArgument / pow2z q11EdgeS003G008082P05LogK)) = q11EdgeS003G008082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G008082P05LogY_exact : logCoordinate q11EdgeS003G008082P05LogDown = q11EdgeS003G008082P05LogY := by
  have hBridge1 : q11EdgeS003G008082P05LogDown = N3.frac (1275260759233) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1275260759233 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (175749131457 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G008082P05LogDown - (1 : Rat)) = N3.frac (175749131457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1275260759233 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2374772387009 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G008082P05LogDown + (1 : Rat)) = N3.frac (2374772387009) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (175749131457 : Int) * 1099511627776 * (2374772387009 : Int) = (175749131457 : Int) * 1099511627776 * (2374772387009 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G008082P05LogDown - (1 : Rat)) / (q11EdgeS003G008082P05LogDown + (1 : Rat))) = N3.frac (175749131457) (2374772387009) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G008082P05LogDown = ((q11EdgeS003G008082P05LogDown - (1 : Rat)) / (q11EdgeS003G008082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G008082P05LogDown = N3.frac (175749131457) (2374772387009) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt23 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175749131457 : Int) * 2374772387009 = (175749131457 : Int) * 2374772387009 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G008082P05LogDown = q11EdgeS003G008082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G008082P05LogH0 : Rat := ((2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572 : Rat) / 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385)
def q11EdgeS003G008082P05LogH1 : Rat := ((390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089 : Rat) / 1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755)
def q11EdgeS003G008082P05LogH2 : Rat := ((13865183305684120259922686667806931904378917565585189008473758789955275560032 : Rat) / 69054609277305040710556784622444975406272920577611212962434452013922894134785)
def q11EdgeS003G008082P05LogH3 : Rat := ((351346003258868868136909667102479821464873896238135 : Rat) / 2448943057204414502370518702552062490306381116389197)
def q11EdgeS003G008082P05LogH4 : Rat := ((62312972605975669194112532 : Rat) / 558314845119941943524642019)
def q11EdgeS003G008082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P05LogP1 : Rat := ((30887757207889866942849 : Rat) / 5639543890100423671966081)
def q11EdgeS003G008082P05LogP2 : Rat := ((954053545333552429004302376901461425432236801 : Rat) / 31804455288369019511305437695481331042940014498561)
def q11EdgeS003G008082P05LogP3 : Rat := ((29468574271589315969590214706128262145428352972188061147517701586049 : Rat) / 179362621499493612235212427590766169886423170331457696006323251984215309441)
def q11EdgeS003G008082P05LogP4 : Rat := ((910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601 : Rat) / 1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721)
def q11EdgeS003G008082P05LogP5 : Rat := ((28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249 : Rat) / 5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401)
def q11EdgeS003G008082P05LogP6 : Rat := ((868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401 : Rat) / 32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481)
theorem q11EdgeS003G008082P05LogH6_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 6 0 = q11EdgeS003G008082P05LogH6 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G008082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G008082P05LogH5_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 5 1 = q11EdgeS003G008082P05LogH5 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5639543890100423671966081 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH6)) = q11EdgeS003G008082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 5 0 q11EdgeS003G008082P05LogH6 q11EdgeS003G008082P05LogH5 q11EdgeS003G008082P05LogH6_exact hBridge32
theorem q11EdgeS003G008082P05LogH4_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 4 2 = q11EdgeS003G008082P05LogH4 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH4 = N3.frac (62312972605975669194112532) (558314845119941943524642019) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62034982791104660391626891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (1 : Int) * (62034982791104660391626891 : Int) = (30887757207889866942849 : Int) * 5639543890100423671966081 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH5) = N3.frac (30887757207889866942849) (62034982791104660391626891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62034982791104660391626891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (558314845119941943524642019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62034982791104660391626891 + (30887757207889866942849 : Int) * 9) * (558314845119941943524642019 : Int) = (62312972605975669194112532 : Int) * 9 * 62034982791104660391626891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH5)) = N3.frac (62312972605975669194112532) (558314845119941943524642019) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (558314845119941943524642019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (558314845119941943524642019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62312972605975669194112532 : Int) * 558314845119941943524642019 = (62312972605975669194112532 : Int) * 558314845119941943524642019 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH5)) = q11EdgeS003G008082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 4 1 q11EdgeS003G008082P05LogH5 q11EdgeS003G008082P05LogH4 q11EdgeS003G008082P05LogH5_exact hBridge32
theorem q11EdgeS003G008082P05LogH3_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 3 3 = q11EdgeS003G008082P05LogH3 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH3 = N3.frac (351346003258868868136909667102479821464873896238135) (2448943057204414502370518702552062490306381116389197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH4 = N3.frac (62312972605975669194112532) (558314845119941943524642019) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (558314845119941943524642019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (349849008172059214624359814650294641472340159484171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (62312972605975669194112532 : Int) * (349849008172059214624359814650294641472340159484171 : Int) = (213856440972807644649978921740739998933390964852 : Int) * 5639543890100423671966081 * 558314845119941943524642019 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH4) = N3.frac (213856440972807644649978921740739998933390964852) (349849008172059214624359814650294641472340159484171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (349849008172059214624359814650294641472340159484171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2448943057204414502370518702552062490306381116389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 349849008172059214624359814650294641472340159484171 + (213856440972807644649978921740739998933390964852 : Int) * 7) * (2448943057204414502370518702552062490306381116389197 : Int) = (351346003258868868136909667102479821464873896238135 : Int) * 7 * 349849008172059214624359814650294641472340159484171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH4)) = N3.frac (351346003258868868136909667102479821464873896238135) (2448943057204414502370518702552062490306381116389197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2448943057204414502370518702552062490306381116389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2448943057204414502370518702552062490306381116389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (351346003258868868136909667102479821464873896238135 : Int) * 2448943057204414502370518702552062490306381116389197 = (351346003258868868136909667102479821464873896238135 : Int) * 2448943057204414502370518702552062490306381116389197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH4)) = q11EdgeS003G008082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 3 2 q11EdgeS003G008082P05LogH4 q11EdgeS003G008082P05LogH3 q11EdgeS003G008082P05LogH4_exact hBridge32
theorem q11EdgeS003G008082P05LogH2_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 2 4 = q11EdgeS003G008082P05LogH2 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH2 = N3.frac (13865183305684120259922686667806931904378917565585189008473758789955275560032) (69054609277305040710556784622444975406272920577611212962434452013922894134785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH3 = N3.frac (351346003258868868136909667102479821464873896238135) (2448943057204414502370518702552062490306381116389197) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2448943057204414502370518702552062490306381116389197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13810921855461008142111356924488995081254584115522242592486890402784578826957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (351346003258868868136909667102479821464873896238135 : Int) * (13810921855461008142111356924488995081254584115522242592486890402784578826957 : Int) = (10852290044622423562265948663587364624866690012589283197373677434139346615 : Int) * 5639543890100423671966081 * 2448943057204414502370518702552062490306381116389197 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH3) = N3.frac (10852290044622423562265948663587364624866690012589283197373677434139346615) (13810921855461008142111356924488995081254584115522242592486890402784578826957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13810921855461008142111356924488995081254584115522242592486890402784578826957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (69054609277305040710556784622444975406272920577611212962434452013922894134785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13810921855461008142111356924488995081254584115522242592486890402784578826957 + (10852290044622423562265948663587364624866690012589283197373677434139346615 : Int) * 5) * (69054609277305040710556784622444975406272920577611212962434452013922894134785 : Int) = (13865183305684120259922686667806931904378917565585189008473758789955275560032 : Int) * 5 * 13810921855461008142111356924488995081254584115522242592486890402784578826957 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH3)) = N3.frac (13865183305684120259922686667806931904378917565585189008473758789955275560032) (69054609277305040710556784622444975406272920577611212962434452013922894134785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (69054609277305040710556784622444975406272920577611212962434452013922894134785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69054609277305040710556784622444975406272920577611212962434452013922894134785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13865183305684120259922686667806931904378917565585189008473758789955275560032 : Int) * 69054609277305040710556784622444975406272920577611212962434452013922894134785 = (13865183305684120259922686667806931904378917565585189008473758789955275560032 : Int) * 69054609277305040710556784622444975406272920577611212962434452013922894134785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH3)) = q11EdgeS003G008082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 2 3 q11EdgeS003G008082P05LogH3 q11EdgeS003G008082P05LogH2 q11EdgeS003G008082P05LogH3_exact hBridge32
theorem q11EdgeS003G008082P05LogH1_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 1 5 = q11EdgeS003G008082P05LogH1 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH1 = N3.frac (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089) (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH2 = N3.frac (13865183305684120259922686667806931904378917565585189008473758789955275560032) (69054609277305040710556784622444975406272920577611212962434452013922894134785) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (69054609277305040710556784622444975406272920577611212962434452013922894134785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (13865183305684120259922686667806931904378917565585189008473758789955275560032 : Int) * (389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585 : Int) = (428264415588858937904151798326539840256218031216382805939117604731465043176906711742669042212611168 : Int) * 5639543890100423671966081 * 69054609277305040710556784622444975406272920577611212962434452013922894134785 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH2) = N3.frac (428264415588858937904151798326539840256218031216382805939117604731465043176906711742669042212611168) (389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585 + (428264415588858937904151798326539840256218031216382805939117604731465043176906711742669042212611168 : Int) * 3) * (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 : Int) = (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089 : Int) * 3 * 389436499833097675435231748375742209714084399386561494255548721181606723547016701189672121984362227585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH2)) = N3.frac (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089) (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089 : Int) * 1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 = (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089 : Int) * 1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH2)) = q11EdgeS003G008082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 1 4 q11EdgeS003G008082P05LogH2 q11EdgeS003G008082P05LogH1 q11EdgeS003G008082P05LogH2_exact hBridge32
theorem q11EdgeS003G008082P05LogH0_exact : hsum (q11EdgeS003G008082P05LogY ^ 2) 0 6 = q11EdgeS003G008082P05LogH0 := by
  have hBridge1 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt2 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge6 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge8 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G008082P05LogH0 = N3.frac (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572) (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G008082P05LogH1 = N3.frac (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089) (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755) := rfl
  have hInt19 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30887757207889866942849 : Int) * (390721293079864252248944203770721829234853053480210642673366073995801118676547421324900129111000061089 : Int) * (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) = (4022834812201208748854326409969559702679495476844846809884184147843134366627688991348254314064095288977150343653773557234187 : Int) * 5639543890100423671966081 * 1168309499499293026305695245127226629142253198159684482766646163544820170641050103569016365953086682755 := rfl
  have hBridge23 : ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH1) = N3.frac (4022834812201208748854326409969559702679495476844846809884184147843134366627688991348254314064095288977150343653773557234187) (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 + (4022834812201208748854326409969559702679495476844846809884184147843134366627688991348254314064095288977150343653773557234187 : Int) * 1) * (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) = (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572 : Int) * 1 * 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH1)) = N3.frac (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572) (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572 : Int) * 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 = (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572 : Int) * 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G008082P05LogY ^ 2) * q11EdgeS003G008082P05LogH1)) = q11EdgeS003G008082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 0 5 q11EdgeS003G008082P05LogH1 q11EdgeS003G008082P05LogH0 q11EdgeS003G008082P05LogH1_exact hBridge32
theorem q11EdgeS003G008082P05LogP0_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P05LogP0 := by
  have hBridge1 : q11EdgeS003G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G008082P05LogP1_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P05LogP1 := by
  have hBridge1 : q11EdgeS003G008082P05LogP1 = N3.frac (30887757207889866942849) (5639543890100423671966081) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30887757207889866942849 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 1 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP0 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30887757207889866942849 : Int) * 5639543890100423671966081 = (30887757207889866942849 : Int) * 5639543890100423671966081 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP0 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 0 q11EdgeS003G008082P05LogP0 q11EdgeS003G008082P05LogP1 q11EdgeS003G008082P05LogP0_exact hBridge19
theorem q11EdgeS003G008082P05LogP2_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P05LogP2 := by
  have hBridge1 : q11EdgeS003G008082P05LogP2 = N3.frac (954053545333552429004302376901461425432236801) (31804455288369019511305437695481331042940014498561) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP1 = N3.frac (30887757207889866942849) (5639543890100423671966081) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31804455288369019511305437695481331042940014498561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30887757207889866942849 : Int) * (30887757207889866942849 : Int) * (31804455288369019511305437695481331042940014498561 : Int) = (954053545333552429004302376901461425432236801 : Int) * 5639543890100423671966081 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP1 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (954053545333552429004302376901461425432236801) (31804455288369019511305437695481331042940014498561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31804455288369019511305437695481331042940014498561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31804455288369019511305437695481331042940014498561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (954053545333552429004302376901461425432236801 : Int) * 31804455288369019511305437695481331042940014498561 = (954053545333552429004302376901461425432236801 : Int) * 31804455288369019511305437695481331042940014498561 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP1 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 1 q11EdgeS003G008082P05LogP1 q11EdgeS003G008082P05LogP2 q11EdgeS003G008082P05LogP1_exact hBridge19
theorem q11EdgeS003G008082P05LogP3_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P05LogP3 := by
  have hBridge1 : q11EdgeS003G008082P05LogP3 = N3.frac (29468574271589315969590214706128262145428352972188061147517701586049) (179362621499493612235212427590766169886423170331457696006323251984215309441) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP2 = N3.frac (954053545333552429004302376901461425432236801) (31804455288369019511305437695481331042940014498561) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (31804455288369019511305437695481331042940014498561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (179362621499493612235212427590766169886423170331457696006323251984215309441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (954053545333552429004302376901461425432236801 : Int) * (30887757207889866942849 : Int) * (179362621499493612235212427590766169886423170331457696006323251984215309441 : Int) = (29468574271589315969590214706128262145428352972188061147517701586049 : Int) * 31804455288369019511305437695481331042940014498561 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP2 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (29468574271589315969590214706128262145428352972188061147517701586049) (179362621499493612235212427590766169886423170331457696006323251984215309441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (179362621499493612235212427590766169886423170331457696006323251984215309441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (179362621499493612235212427590766169886423170331457696006323251984215309441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29468574271589315969590214706128262145428352972188061147517701586049 : Int) * 179362621499493612235212427590766169886423170331457696006323251984215309441 = (29468574271589315969590214706128262145428352972188061147517701586049 : Int) * 179362621499493612235212427590766169886423170331457696006323251984215309441 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP2 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 2 q11EdgeS003G008082P05LogP2 q11EdgeS003G008082P05LogP3 q11EdgeS003G008082P05LogP2_exact hBridge19
theorem q11EdgeS003G008082P05LogP4_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P05LogP4 := by
  have hBridge1 : q11EdgeS003G008082P05LogP4 = N3.frac (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601) (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP3 = N3.frac (29468574271589315969590214706128262145428352972188061147517701586049) (179362621499493612235212427590766169886423170331457696006323251984215309441) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (179362621499493612235212427590766169886423170331457696006323251984215309441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29468574271589315969590214706128262145428352972188061147517701586049 : Int) * (30887757207889866942849 : Int) * (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 : Int) = (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601 : Int) * 179362621499493612235212427590766169886423170331457696006323251984215309441 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP3 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601) (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601 : Int) * 1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 = (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601 : Int) * 1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP3 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 3 q11EdgeS003G008082P05LogP3 q11EdgeS003G008082P05LogP4 q11EdgeS003G008082P05LogP3_exact hBridge19
theorem q11EdgeS003G008082P05LogP5_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P05LogP5 := by
  have hBridge1 : q11EdgeS003G008082P05LogP5 = N3.frac (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249) (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP4 = N3.frac (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601) (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (910218167363520779781088228764200954760687769199471238569522850020198582320631502138713601 : Int) * (30887757207889866942849 : Int) * (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 : Int) = (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249 : Int) * 1011523376189864092039562982794135609646972465939120764300126548523653827394848574518628888271070721 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP4 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249) (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249 : Int) * 5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 = (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249 : Int) * 5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP4 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 4 q11EdgeS003G008082P05LogP4 q11EdgeS003G008082P05LogP5 q11EdgeS003G008082P05LogP4_exact hBridge19
theorem q11EdgeS003G008082P05LogP6_exact : (q11EdgeS003G008082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P05LogP6 := by
  have hBridge1 : q11EdgeS003G008082P05LogP6 = N3.frac (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401) (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481) := rfl
  have hBridge2 : q11EdgeS003G008082P05LogP5 = N3.frac (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249) (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401) := rfl
  have hBridge3 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hInt4 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge8 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge10 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge9.trans hBridge8
  have hInt11 : (5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28114597759734894212494963483063194297602454452274900547301154956395733691137392115325831157703932084251445989249 : Int) * (30887757207889866942849 : Int) * (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 : Int) = (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401 : Int) * 5704530475885300411908628717793417489085578608458514931249794579483636643622868399706214311592330024939805969913241064214401 * 5639543890100423671966081 := rfl
  have hBridge15 : (q11EdgeS003G008082P05LogP5 * (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401) (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401 : Int) * 32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 = (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401 : Int) * 32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 := rfl
  have hBridge19 : (q11EdgeS003G008082P05LogP5 * (q11EdgeS003G008082P05LogY ^ 2)) = q11EdgeS003G008082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05LogY ^ 2) 5 q11EdgeS003G008082P05LogP5 q11EdgeS003G008082P05LogP6 q11EdgeS003G008082P05LogP5_exact hBridge19
def q11EdgeS003G008082P05LogPositive : QI := ⟨((57822749489 : Rat) / 68719476736), ((462581995913 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P05LogPositive_exact : logPos q11EdgeS003G008082P05LogArgument q11EdgeS003G008082P05LogK = q11EdgeS003G008082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G008082P05LogArgument q11EdgeS003G008082P05LogK q11EdgeS003G008082P05LogDown q11EdgeS003G008082P05LogUp q11EdgeS003G008082P05LogY q11EdgeS003G008082P05LogH0 q11EdgeS003G008082P05LogP6 q11EdgeS003G008082P05LogPositive
    q11EdgeS003G008082P05LogDown_exact q11EdgeS003G008082P05LogUp_exact q11EdgeS003G008082P05LogY_exact q11EdgeS003G008082P05LogH0_exact q11EdgeS003G008082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05LogDown = N3.frac (1275260759233) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P05LogUp = N3.frac (637630379617) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P05LogY = N3.frac (175749131457) (2374772387009) := rfl
  have hBridge7 : q11EdgeS003G008082P05LogH0 = N3.frac (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572) (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385) := rfl
  have hBridge8 : q11EdgeS003G008082P05LogP6 = N3.frac (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401) (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1275260759233 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1275260759232 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G008082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2374772387009 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2374772387008 rfl
  have hInt15 : (0 : Int) * 2374772387009 ≤ (175749131457 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 175749131457 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G008082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (175749131457 : Int) * (2200267068028041867333676382760435293000627259733373095341055097249043242161432022878240764277111154890802448760251583279778572 : Int) * (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) = (386695026179368291904326044676859990848109552254338270903122086535502019834107001404197367585834157937104728047382962186230187460279739404 : Int) * 2374772387009 * 2196244233215840658584822056350465733297947764256528248531170913101200107794804333886892509963047059601825298416597809722544385 := rfl
  have hBridge21 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0) = N3.frac (386695026179368291904326044676859990848109552254338270903122086535502019834107001404197367585834157937104728047382962186230187460279739404) (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (386695026179368291904326044676859990848109552254338270903122086535502019834107001404197367585834157937104728047382962186230187460279739404 : Int) * (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) = (773390052358736583808652089353719981696219104508676541806244173071004039668214002808394735171668315874209456094765924372460374920559478808 : Int) * 1 * 5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) = N3.frac (773390052358736583808652089353719981696219104508676541806244173071004039668214002808394735171668315874209456094765924372460374920559478808) (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (76398683702879392652340209207186853761085274938416839978791158351150276513236480413958656396689564196486225303711513565701823222011995653390749136421264255739329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (175749131457 : Int) * (868396869600175784279258532316768318633694852828623282958914127927198489741256390776899198021930336419402080492676203208603650151430401 : Int) * (76398683702879392652340209207186853761085274938416839978791158351150276513236480413958656396689564196486225303711513565701823222011995653390749136421264255739329 : Int) = (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 2374772387009 * 32170949991170608176024607672685825402445654472651078997297309672724689941487835821162117072527298652152249240315149126137698719956000720043383732481 := rfl
  have hBridge31 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) = N3.frac (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257) (76398683702879392652340209207186853761085274938416839978791158351150276513236480413958656396689564196486225303711513565701823222011995653390749136421264255739329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2374772387009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (175749131457 : Int) * (175749131457 : Int) * (5639543890100423671966081 : Int) = (30887757207889866942849 : Int) * 2374772387009 * 2374772387009 := rfl
  have hBridge36 : (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) = N3.frac (30887757207889866942849) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G008082P05LogY ^ 2) = (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogY) := pow_two q11EdgeS003G008082P05LogY
  have hBridge38 : (q11EdgeS003G008082P05LogY ^ 2) = N3.frac (30887757207889866942849) (5639543890100423671966081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5639543890100423671966081 - (30887757207889866942849 : Int) * 1) * (5639543890100423671966081 : Int) = (5608656132892533805023232 : Int) * 1 * 5639543890100423671966081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2)) = N3.frac (5608656132892533805023232) (5639543890100423671966081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (76398683702879392652340209207186853761085274938416839978791158351150276513236480413958656396689564196486225303711513565701823222011995653390749136421264255739329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5639543890100423671966081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (75980248446553213007121927226175775235149929246307033356679903758011023496050047216396161643335768727040750670876108961099521545196821951983290368091111490060288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5608656132892533805023232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 5639543890100423671966081 * (75980248446553213007121927226175775235149929246307033356679903758011023496050047216396161643335768727040750670876108961099521545196821951983290368091111490060288 : Int) = (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 76398683702879392652340209207186853761085274938416839978791158351150276513236480413958656396689564196486225303711513565701823222011995653390749136421264255739329 * (5608656132892533805023232 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))) = N3.frac (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257) (75980248446553213007121927226175775235149929246307033356679903758011023496050047216396161643335768727040750670876108961099521545196821951983290368091111490060288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (75980248446553213007121927226175775235149929246307033356679903758011023496050047216396161643335768727040750670876108961099521545196821951983290368091111490060288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * (37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 : Int) = (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 1 * 75980248446553213007121927226175775235149929246307033356679903758011023496050047216396161643335768727040750670876108961099521545196821951983290368091111490060288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2)))) = N3.frac (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257) (37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G008082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G008082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G008082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((637630379617 : Int) * 1099511627776 - (1275260759233 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1275260759233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1275260759233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1275260759233 : Int) = (1 : Int) * 1099511627776 * (1275260759233 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) / q11EdgeS003G008082P05LogDown) = N3.frac (1) (1275260759233) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((773390052358736583808652089353719981696219104508676541806244173071004039668214002808394735171668315874209456094765924372460374920559478808 : Int) * 37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 - (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465) * (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) = (2168839430139894126676691120418432133608781734602701141792629044633300273539447438918812731758655868179477323883486226336531828478386489497583895812629526064494783 : Int) * 5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 * 37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) = N3.frac (2168839430139894126676691120418432133608781734602701141792629044633300273539447438918812731758655868179477323883486226336531828478386489497583895812629526064494783) (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G008082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2168839430139894126676691120418432133608781734602701141792629044633300273539447438918812731758655868179477323883486226336531828478386489497583895812629526064494783 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) * (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Int) = (1173681947280607700798552984454276411459700707678191803189990842176756488605463097430984435208422907499457719747284449986043934921246413674937340068842131307770072416914957780623 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogK : Rat) * L2.lo)) = N3.frac (1173681947280607700798552984454276411459700707678191803189990842176756488605463097430984435208422907499457719747284449986043934921246413674937340068842131307770072416914957780623) (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((773390052358736583808652089353719981696219104508676541806244173071004039668214002808394735171668315874209456094765924372460374920559478808 : Int) * 37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 + (152619995592208580941603481794628597996966099319401981649077106999051722299267935338990619511994109064269730929846645363444528103873779501935224257 : Int) * 5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465) * (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) = (2168839430140011644073297121025757168289763598623158805689104984159170062911836708744983168068866890956501559347465714029347810395316341784223878622846016187172673 : Int) * 5215580160168732805098072482656907416532826985924470398975606747447087090770435595152673952902348580113625357014187728699527917167399894465 * 37990124223276606503560963613087887617574964623153516678339951879005511748025023608198080821667884363520375335438054480549760772598410975991645184045555745030144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) = N3.frac (2168839430140011644073297121025757168289763598623158805689104984159170062911836708744983168068866890956501559347465714029347810395316341784223878622846016187172673) (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1275260759233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((2168839430140011644073297121025757168289763598623158805689104984159170062911836708744983168068866890956501559347465714029347810395316341784223878622846016187172673 : Int) * 1275260759233 + (1 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) * (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) = (2168839430151480826136703789436462352743215858228923076595970572736306857987442300064188443883192666702890874641253903148002407772734066207838844128935501712492353 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 * 1275260759233 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) / q11EdgeS003G008082P05LogDown)) = N3.frac (2168839430151480826136703789436462352743215858228923076595970572736306857987442300064188443883192666702890874641253903148002407772734066207838844128935501712492353) (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G008082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((2168839430151480826136703789436462352743215858228923076595970572736306857987442300064188443883192666702890874641253903148002407772734066207838844128935501712492353 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440) * (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Int) = (1173681947281712694568641072188879502951238287654966092467650057100893669731977126229926317737445737758072241906299133928021047099905016168725735589410632195998904031967899957617 : Int) * 14626197825961493503870970991038836732766361379914103921160881473417122022989634089156261116342135479955344504143650975011657897450388225756783395857538961836605440 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) / q11EdgeS003G008082P05LogDown)) + ((q11EdgeS003G008082P05LogK : Rat) * L2.hi)) = N3.frac (1173681947281712694568641072188879502951238287654966092467650057100893669731977126229926317737445737758072241906299133928021047099905016168725735589410632195998904031967899957617) (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (925163991824 : Int) * 1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 ≤ (1173681947280607700798552984454276411459700707678191803189990842176756488605463097430984435208422907499457719747284449986043934921246413674937340068842131307770072416914957780623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1189905010477736189067927259197943296192381153039653412222562280223934417287220332026778216568354329068491349695296870410862564894340058938400478786439562803563745535111041384448 rfl
  have hInt114 : (1173681947280607700798552984454276411459700707678191803189990842176756488605463097430984435208422907499457719747284449986043934921246413674937340068842131307770072416914957780623 : Int) * 1099511627776 < ((925163991824 : Int)+1) * 1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204957910851904533576017575610295375374235036908819938413050348085040995366667806663813702028117026365482392231244551003670849703208256658826941625389332940436254464888958615551 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogK : Rat) * L2.lo))) = N3.frac (925163991824) 1099511627776 := root129_rdn_cert (925163991824 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((925163991826 : Int)-1) * 1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 < (1173681947281712694568641072188879502951238287654966092467650057100893669731977126229926317737445737758072241906299133928021047099905016168725735589410632195998904031967899957617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009995587979987910404527831532044913964648040515766693831254024652544201857663679243853958287683279205174661098178396289002906427403431060752358903195153701035222979789079969791 rfl
  have hInt118 : (1173681947281712694568641072188879502951238287654966092467650057100893669731977126229926317737445737758072241906299133928021047099905016168725735589410632195998904031967899957617 : Int) * 1099511627776 ≤ (925163991826 : Int) * 1394862921329640722643944834808238671566616189948473350635612628308975412653888138690591918596471355433973741926541421414533414597548315597227420411828895744000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384867333349652812239417003276193757601968149432706656804358603656431210796224459446737960308788076228799080828363025125530508170144884536475061508633742042964777020210920030208 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) / q11EdgeS003G008082P05LogDown)) + ((q11EdgeS003G008082P05LogK : Rat) * L2.hi))) = N3.frac (925163991826) 1099511627776 := root129_rup_cert (925163991826 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G008082P05LogPositive.lo = N3.frac (57822749489) (68719476736) := rfl
  have hBridge121 : q11EdgeS003G008082P05LogPositive.hi = N3.frac (462581995913) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (925163991824 : Int) * 68719476736 = (57822749489 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogK : Rat) * L2.lo))) = q11EdgeS003G008082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (925163991826 : Int) * 549755813888 = (462581995913 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G008082P05LogY * q11EdgeS003G008082P05LogP6) / ((1 : Rat) - (q11EdgeS003G008082P05LogY ^ 2))))) + ((q11EdgeS003G008082P05LogUp - q11EdgeS003G008082P05LogDown) / q11EdgeS003G008082P05LogDown)) + ((q11EdgeS003G008082P05LogK : Rat) * L2.hi))) = q11EdgeS003G008082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G008082P05LogValue : QI := ⟨((57822749489 : Rat) / 68719476736), ((462581995913 : Rat) / 549755813888)⟩
theorem q11EdgeS003G008082P05LogValue_exact : logI q11EdgeS003G008082P05LogArgument = q11EdgeS003G008082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G008082P05LogArgument q11EdgeS003G008082P05LogK q11EdgeS003G008082P05LogPositive q11EdgeS003G008082P05LogValue q11EdgeS003G008082P05LogK_exact q11EdgeS003G008082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05LogArgument = N3.frac (236634945507768465540496039000649) (102011636537894157474042006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102011636537894157474042006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102011636537894157474042006249999 rfl
  have hInt7 : (0 : Int) * 102011636537894157474042006250000 < (236634945507768465540496039000649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236634945507768465540496039000648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G008082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P05LogPositive.lo = N3.frac (57822749489) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G008082P05LogPositive.hi = N3.frac (462581995913) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G008082P05LogValue.lo = N3.frac (57822749489) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G008082P05LogValue.hi = N3.frac (462581995913) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (57822749489 : Int) * 68719476736 = (57822749489 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G008082P05LogPositive.lo = q11EdgeS003G008082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (462581995913 : Int) * 549755813888 = (462581995913 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G008082P05LogPositive.hi = q11EdgeS003G008082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G008082P05AtanMagnitude : Rat := ((15211396941984157 : Rat) / 2290927450000000)
def q11EdgeS003G008082P05AtanReduced : Rat := ((2290927450000000 : Rat) / 15211396941984157)
def q11EdgeS003G008082P05AtanRatio : Rat := ((-6047687141984157 : Rat) / 63136515217936628)
def q11EdgeS003G008082P05AtanDown : Rat := ((-105319438535 : Rat) / 1099511627776)
def q11EdgeS003G008082P05AtanUp : Rat := ((-52659719267 : Rat) / 549755813888)
def q11EdgeS003G008082P05AtanIndex : Nat := 1
theorem q11EdgeS003G008082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G008082P05AtanArgument = q11EdgeS003G008082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G008082P05AtanArgument = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2290927450000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290927449999999 rfl
  have hInt5 : (0 : Int) * 2290927450000000 ≤ (15211396941984157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15211396941984157 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G008082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G008082P05AtanMagnitude = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hInt8 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15211396941984157 : Int) * 2290927450000000 = (15211396941984157 : Int) * 2290927450000000 := rfl
  have hBridge11 : q11EdgeS003G008082P05AtanArgument = q11EdgeS003G008082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G008082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G008082P05AtanMagnitude = q11EdgeS003G008082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G008082P05AtanMagnitude = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2290927450000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290927449999999 rfl
  have hInt5 : (1 : Int) * 2290927450000000 < (15211396941984157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12920469491984156 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2290927450000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2290927450000000 * (15211396941984157 : Int) = (2290927450000000 : Int) * 1 * (15211396941984157 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G008082P05AtanMagnitude) = N3.frac (2290927450000000) (15211396941984157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G008082P05AtanReduced = N3.frac (2290927450000000) (15211396941984157) := rfl
  have hInt14 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2290927450000000 : Int) * 15211396941984157 = (2290927450000000 : Int) * 15211396941984157 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G008082P05AtanMagnitude) = q11EdgeS003G008082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G008082P05AtanIndex_exact : atIdx q11EdgeS003G008082P05AtanReduced = q11EdgeS003G008082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G008082P05AtanReduced = N3.frac (2290927450000000) (15211396941984157) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (15211396941984157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15211396941984156 rfl
  have hInt12 : (1 : Int) * 15211396941984157 ≤ (2290927450000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3116022658015843 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G008082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (15211396941984157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15211396941984156 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2290927450000000 : Int) * 8 < (3 : Int) * 15211396941984157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27306771225952470 rfl
  have hBridge25 : q11EdgeS003G008082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G008082P05AtanIndex]
theorem q11EdgeS003G008082P05AtanRatio_exact : (q11EdgeS003G008082P05AtanReduced - (q11EdgeS003G008082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G008082P05AtanReduced * ((q11EdgeS003G008082P05AtanIndex : Rat) / 4)) = q11EdgeS003G008082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G008082P05AtanReduced = N3.frac (2290927450000000) (15211396941984157) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G008082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G008082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G008082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (60845587767936628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2290927450000000 : Int) * 4 - (1 : Int) * 15211396941984157) * (60845587767936628 : Int) = (-6047687141984157 : Int) * 15211396941984157 * 4 := rfl
  have hBridge16 : (q11EdgeS003G008082P05AtanReduced - ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-6047687141984157) (60845587767936628) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2290927450000000 : Int) * (1 : Int) * (15211396941984157 : Int) = (572731862500000 : Int) * 15211396941984157 * 4 := rfl
  have hBridge22 : (q11EdgeS003G008082P05AtanReduced * ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (572731862500000) (15211396941984157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 15211396941984157 + (572731862500000 : Int) * 1) * (15211396941984157 : Int) = (15784128804484157 : Int) * 1 * 15211396941984157 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G008082P05AtanReduced * ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15784128804484157) (15211396941984157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (60845587767936628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (15211396941984157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63136515217936628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15784128804484157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-6047687141984157 : Int) * 15211396941984157 * (63136515217936628 : Int) = (-6047687141984157 : Int) * 60845587767936628 * (15784128804484157 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G008082P05AtanReduced - ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P05AtanReduced * ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-6047687141984157) (63136515217936628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G008082P05AtanRatio = N3.frac (-6047687141984157) (63136515217936628) := rfl
  have hInt35 : (63136515217936628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (63136515217936628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-6047687141984157 : Int) * 63136515217936628 = (-6047687141984157 : Int) * 63136515217936628 := rfl
  have hBridge38 : ((q11EdgeS003G008082P05AtanReduced - ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G008082P05AtanReduced * ((q11EdgeS003G008082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G008082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G008082P05AtanDown_exact : rdn q11EdgeS003G008082P05AtanRatio = q11EdgeS003G008082P05AtanDown := by
  have hBridge1 : q11EdgeS003G008082P05AtanRatio = N3.frac (-6047687141984157) (63136515217936628) := rfl
  have hInt2 : 0 < (63136515217936628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-105319438535 : Int) * 63136515217936628 ≤ (-6047687141984157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46583128698015148 rfl
  have hInt4 : (-6047687141984157 : Int) * 1099511627776 < ((-105319438535 : Int)+1) * 63136515217936628 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16553386519921479 rfl
  have hBridge5 : (rdn q11EdgeS003G008082P05AtanRatio) = N3.frac (-105319438535) 1099511627776 := root129_rdn_cert (-105319438535 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105319438535 : Int) * 1099511627776 = (-105319438535 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G008082P05AtanRatio) = q11EdgeS003G008082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G008082P05AtanUp_exact : rup q11EdgeS003G008082P05AtanRatio = q11EdgeS003G008082P05AtanUp := by
  have hBridge1 : q11EdgeS003G008082P05AtanRatio = N3.frac (-6047687141984157) (63136515217936628) := rfl
  have hInt2 : 0 < (63136515217936628 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-105319438534 : Int)-1) * 63136515217936628 < (-6047687141984157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46583128698015147 rfl
  have hInt4 : (-6047687141984157 : Int) * 1099511627776 ≤ (-105319438534 : Int) * 63136515217936628 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16553386519921480 rfl
  have hBridge5 : (rup q11EdgeS003G008082P05AtanRatio) = N3.frac (-105319438534) 1099511627776 := root129_rup_cert (-105319438534 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G008082P05AtanUp = N3.frac (-52659719267) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-105319438534 : Int) * 549755813888 = (-52659719267 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G008082P05AtanRatio) = q11EdgeS003G008082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G008082P05AtanH0 : Rat := ((1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G008082P05AtanH1 : Rat := ((490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G008082P05AtanH2 : Rat := ((1216457285280541501976789668806618429485642882603042445760721800446984335893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G008082P05AtanH3 : Rat := ((143663872058144928613391400390115263347819111352799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G008082P05AtanH4 : Rat := ((13198354358560972135251911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G008082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G008082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G008082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G008082P05AtanP1 : Rat := ((11092184133327642946225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G008082P05AtanP2 : Rat := ((123036548847645513467919984396060998241750625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G008082P05AtanP3 : Rat := ((1364744054947245056255298560118627613107368633516574844576735140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G008082P05AtanP4 : Rat := ((15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G008082P05AtanP5 : Rat := ((167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G008082P05AtanP6 : Rat := ((1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G008082P05AtanH6_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 6 0 = q11EdgeS003G008082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G008082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G008082P05AtanH5_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 5 1 = q11EdgeS003G008082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11092184133327642946225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH6)) = q11EdgeS003G008082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 5 0 q11EdgeS003G008082P05AtanH6 q11EdgeS003G008082P05AtanH5 q11EdgeS003G008082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d97e20110a425aed : q11EdgeS003G008082P05AtanH4 = N3.frac (13198354358560972135251911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanH4_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 4 2 = q11EdgeS003G008082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH4 = N3.frac (13198354358560972135251911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d97e20110a425aed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11092184133327642946225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11092184133327642946225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH5) = N3.frac (-11092184133327642946225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11092184133327642946225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13198354358560972135251911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH5)) = N3.frac (13198354358560972135251911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13198354358560972135251911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13198354358560972135251911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH5)) = q11EdgeS003G008082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 4 1 q11EdgeS003G008082P05AtanH5 q11EdgeS003G008082P05AtanH4 q11EdgeS003G008082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d61bd58192a93102 : q11EdgeS003G008082P05AtanH3 = N3.frac (143663872058144928613391400390115263347819111352799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanH3_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 3 3 = q11EdgeS003G008082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH3 = N3.frac (143663872058144928613391400390115263347819111352799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d61bd58192a93102
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH4 = N3.frac (13198354358560972135251911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d97e20110a425aed
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11092184133327642946225 : Int) * (13198354358560972135251911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-146398576802065755539056864113822228302601485975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH4) = N3.frac (-146398576802065755539056864113822228302601485975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-146398576802065755539056864113822228302601485975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143663872058144928613391400390115263347819111352799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH4)) = N3.frac (143663872058144928613391400390115263347819111352799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143663872058144928613391400390115263347819111352799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143663872058144928613391400390115263347819111352799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH4)) = q11EdgeS003G008082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 3 2 q11EdgeS003G008082P05AtanH4 q11EdgeS003G008082P05AtanH3 q11EdgeS003G008082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4b9983c751a575aa : q11EdgeS003G008082P05AtanH2 = N3.frac (1216457285280541501976789668806618429485642882603042445760721800446984335893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanH2_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 2 4 = q11EdgeS003G008082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH2 = N3.frac (1216457285280541501976789668806618429485642882603042445760721800446984335893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9983c751a575aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH3 = N3.frac (143663872058144928613391400390115263347819111352799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d61bd58192a93102
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11092184133327642946225 : Int) * (143663872058144928613391400390115263347819111352799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1593546122175767684887099841644820396560691586352298443510259409760233775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH3) = N3.frac (-1593546122175767684887099841644820396560691586352298443510259409760233775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1593546122175767684887099841644820396560691586352298443510259409760233775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216457285280541501976789668806618429485642882603042445760721800446984335893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH3)) = N3.frac (1216457285280541501976789668806618429485642882603042445760721800446984335893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216457285280541501976789668806618429485642882603042445760721800446984335893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216457285280541501976789668806618429485642882603042445760721800446984335893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH3)) = q11EdgeS003G008082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 2 3 q11EdgeS003G008082P05AtanH3 q11EdgeS003G008082P05AtanH2 q11EdgeS003G008082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a68bd900b31ba1f : q11EdgeS003G008082P05AtanH1 = N3.frac (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanH1_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 1 5 = q11EdgeS003G008082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH1 = N3.frac (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a68bd900b31ba1f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH2 = N3.frac (1216457285280541501976789668806618429485642882603042445760721800446984335893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4b9983c751a575aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11092184133327642946225 : Int) * (1216457285280541501976789668806618429485642882603042445760721800446984335893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2698633639731928110156223288397232003516193955145981519957370818724600922074582691099481507270785 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH2) = N3.frac (-2698633639731928110156223288397232003516193955145981519957370818724600922074582691099481507270785) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2698633639731928110156223288397232003516193955145981519957370818724600922074582691099481507270785 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH2)) = N3.frac (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH2)) = q11EdgeS003G008082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 1 4 q11EdgeS003G008082P05AtanH2 q11EdgeS003G008082P05AtanH1 q11EdgeS003G008082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_294c38b3718aebdd : q11EdgeS003G008082P05AtanH0 = N3.frac (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanH0_exact : hsum (-q11EdgeS003G008082P05AtanDown ^ 2) 0 6 = q11EdgeS003G008082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge8 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (-11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G008082P05AtanH0 = N3.frac (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_294c38b3718aebdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G008082P05AtanH1 = N3.frac (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a68bd900b31ba1f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11092184133327642946225 : Int) * (490714371657998300923093790836769306469708550709240808337809240588208155733253384364204760575078271 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5443094167300692758525076401390919880976478434943852053992192234210102456573936542651199102471487549003263413020418976975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH1) = N3.frac (-5443094167300692758525076401390919880976478434943852053992192234210102456573936542651199102471487549003263413020418976975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5443094167300692758525076401390919880976478434943852053992192234210102456573936542651199102471487549003263413020418976975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH1)) = N3.frac (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G008082P05AtanDown ^ 2)) * q11EdgeS003G008082P05AtanH1)) = q11EdgeS003G008082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G008082P05AtanDown ^ 2) 0 5 q11EdgeS003G008082P05AtanH1 q11EdgeS003G008082P05AtanH0 q11EdgeS003G008082P05AtanH1_exact hBridge33
theorem q11EdgeS003G008082P05AtanP0_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G008082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G008082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_64727f1199f208fb : q11EdgeS003G008082P05AtanP1 = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP1_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G008082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP1 = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64727f1199f208fb
  have hBridge2 : q11EdgeS003G008082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP0 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11092184133327642946225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11092184133327642946225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP0 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 0 q11EdgeS003G008082P05AtanP0 q11EdgeS003G008082P05AtanP1 q11EdgeS003G008082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fcc22c7988077cb9 : q11EdgeS003G008082P05AtanP2 = N3.frac (123036548847645513467919984396060998241750625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP2_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G008082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP2 = N3.frac (123036548847645513467919984396060998241750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc22c7988077cb9
  have hBridge2 : q11EdgeS003G008082P05AtanP1 = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_64727f1199f208fb
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11092184133327642946225 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (123036548847645513467919984396060998241750625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP1 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (123036548847645513467919984396060998241750625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123036548847645513467919984396060998241750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (123036548847645513467919984396060998241750625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP1 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 1 q11EdgeS003G008082P05AtanP1 q11EdgeS003G008082P05AtanP2 q11EdgeS003G008082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ee2356b29c01bbd1 : q11EdgeS003G008082P05AtanP3 = N3.frac (1364744054947245056255298560118627613107368633516574844576735140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP3_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G008082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP3 = N3.frac (1364744054947245056255298560118627613107368633516574844576735140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee2356b29c01bbd1
  have hBridge2 : q11EdgeS003G008082P05AtanP2 = N3.frac (123036548847645513467919984396060998241750625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fcc22c7988077cb9
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123036548847645513467919984396060998241750625 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1364744054947245056255298560118627613107368633516574844576735140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP2 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (1364744054947245056255298560118627613107368633516574844576735140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1364744054947245056255298560118627613107368633516574844576735140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1364744054947245056255298560118627613107368633516574844576735140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP2 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 2 q11EdgeS003G008082P05AtanP2 q11EdgeS003G008082P05AtanP3 q11EdgeS003G008082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc269f1fc7ef5c14 : q11EdgeS003G008082P05AtanP4 = N3.frac (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP4_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G008082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP4 = N3.frac (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc269f1fc7ef5c14
  have hBridge2 : q11EdgeS003G008082P05AtanP3 = N3.frac (1364744054947245056255298560118627613107368633516574844576735140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ee2356b29c01bbd1
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1364744054947245056255298560118627613107368633516574844576735140625 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP3 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP3 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 3 q11EdgeS003G008082P05AtanP3 q11EdgeS003G008082P05AtanP4 q11EdgeS003G008082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_77f993c278353bf2 : q11EdgeS003G008082P05AtanP5 = N3.frac (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP5_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G008082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP5 = N3.frac (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77f993c278353bf2
  have hBridge2 : q11EdgeS003G008082P05AtanP4 = N3.frac (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cc269f1fc7ef5c14
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15137992352339060528063683742904139693849484618736581169863525492231991667690864687890625 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP4 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP4 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 4 q11EdgeS003G008082P05AtanP4 q11EdgeS003G008082P05AtanP5 q11EdgeS003G008082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_31cac620002a93d8 : q11EdgeS003G008082P05AtanP6 = N3.frac (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanP6_exact : (q11EdgeS003G008082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G008082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G008082P05AtanP6 = N3.frac (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31cac620002a93d8
  have hBridge2 : q11EdgeS003G008082P05AtanP5 = N3.frac (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_77f993c278353bf2
  have hBridge3 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-105319438535 : Int) * (-105319438535 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11092184133327642946225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G008082P05AtanDown ^ 2) = (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanDown) := pow_two q11EdgeS003G008082P05AtanDown
  have hBridge10 : (q11EdgeS003G008082P05AtanDown ^ 2) = N3.frac (11092184133327642946225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167913398581050529039766482088134739288084478745219274811207449532054655404789101141272273913311424455556640625 : Int) * (11092184133327642946225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G008082P05AtanP5 * (q11EdgeS003G008082P05AtanDown ^ 2)) = N3.frac (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G008082P05AtanP5 * (q11EdgeS003G008082P05AtanDown ^ 2)) = q11EdgeS003G008082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G008082P05AtanDown ^ 2) 5 q11EdgeS003G008082P05AtanP5 q11EdgeS003G008082P05AtanP6 q11EdgeS003G008082P05AtanP5_exact hBridge19
def q11EdgeS003G008082P05AtanSeries : QI := ⟨((-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315 : Rat) / (9009 * 2 ^ 520)), ((-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G008082P05AtanShifted : QI := ⟨((2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P05AtanPositive : QI := ⟨((20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G008082P05AtanValue : QI := ⟨((1562751027409 : Rat) / 1099511627776), ((1562751027411 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6bcdb9d119ef0b78 : q11EdgeS003G008082P05AtanSeries.lo = N3.frac (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2a8fecc6d6f6564 : q11EdgeS003G008082P05AtanSeries.hi = N3.frac (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanSeries_exact : atser q11EdgeS003G008082P05AtanRatio = q11EdgeS003G008082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G008082P05AtanRatio q11EdgeS003G008082P05AtanDown q11EdgeS003G008082P05AtanUp q11EdgeS003G008082P05AtanH0 q11EdgeS003G008082P05AtanP6 q11EdgeS003G008082P05AtanSeries
    q11EdgeS003G008082P05AtanDown_exact q11EdgeS003G008082P05AtanUp_exact q11EdgeS003G008082P05AtanH0_exact q11EdgeS003G008082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05AtanDown = N3.frac (-105319438535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G008082P05AtanUp = N3.frac (-52659719267) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G008082P05AtanH0 = N3.frac (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_294c38b3718aebdd
  have hBridge7 : q11EdgeS003G008082P05AtanP6 = N3.frac (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_31cac620002a93d8
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-105319438535 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105319438534 rfl
  have hBridge11 : q11EdgeS003G008082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-105319438535 : Int) * (1784056071346926959873026909796696309029509635995708042337654741848458699601097011335693030720664029636077634764093593932593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-187895783749216248611481669030734146264894805609440196688785806300160038297123765703941720400612842023642296873025134491170977396671255 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) = N3.frac (-187895783749216248611481669030734146264894805609440196688785806300160038297123765703941720400612842023642296873025134491170977396671255) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G008082P05AtanDown) = N3.frac (105319438535) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-105319438535) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (105319438535 : Int) * (1862526335513849033307901628433420873074742527196417247319418876603656862984134744765104729206758757603416098177978297431738525390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) = N3.frac (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat)) = N3.frac (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-187895783749216248611481669030734146264894805609440196688785806300160038297123765703941720400612842023642296873025134491170977396671255 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) - (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat))) = N3.frac (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-187895783749216248611481669030734146264894805609440196688785806300160038297123765703941720400612842023642296873025134491170977396671255 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (196160227912969610904740713285620077981581382054013632151271429886377588537288495931446360540529048277985945658085110786925933983069466552734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2952976836824870928906878163246138859480413179492914003515814601724485454420758777135655489932465760369974158724253062586303205648126794606813157135125127299565 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) + (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat))) = N3.frac (-2952976836824870928906878163246138859480413179492914003515814601724485454420758777135655489932465760369974158724253062586303205648126794606813157135125127299565) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-52659719267 : Int) * 1099511627776 - (-105319438535 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G008082P05AtanUp - q11EdgeS003G008082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2952976836824870928906878163246138859480413179492914003515814601724485454420758777135655489932465760369974158724253062586303205648126794606813157135125127299565 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) + (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P05AtanUp - q11EdgeS003G008082P05AtanDown)) = N3.frac (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G008082P05AtanSeries.lo = N3.frac (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bcdb9d119ef0b78
  have hBridge53 : q11EdgeS003G008082P05AtanSeries.hi = N3.frac (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a8fecc6d6f6564
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) - (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat))) = q11EdgeS003G008082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G008082P05AtanDown * q11EdgeS003G008082P05AtanH0) + (((-q11EdgeS003G008082P05AtanDown) * q11EdgeS003G008082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G008082P05AtanUp - q11EdgeS003G008082P05AtanDown)) = q11EdgeS003G008082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_99128a74a05878b4 : q11EdgeS003G008082P05AtanShifted.lo = N3.frac (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e131f7ab9afac6ba : q11EdgeS003G008082P05AtanShifted.hi = N3.frac (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanShifted_exact : atanS q11EdgeS003G008082P05AtanReduced = q11EdgeS003G008082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G008082P05AtanReduced q11EdgeS003G008082P05AtanRatio q11EdgeS003G008082P05AtanIndex q11EdgeS003G008082P05AtanSeries q11EdgeS003G008082P05AtanShifted
    q11EdgeS003G008082P05AtanIndex_exact q11EdgeS003G008082P05AtanRatio_exact q11EdgeS003G008082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G008082P05AtanSeries.lo = N3.frac (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6bcdb9d119ef0b78
  have hBridge9 : q11EdgeS003G008082P05AtanSeries.hi = N3.frac (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2a8fecc6d6f6564
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2952976836825142806982765539126852830109027048920996475311341464618647116622581296473368171787826745025683331985166351106985311611677473951313691415767217143315 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G008082P05AtanSeries.lo) = N3.frac (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2952976836796747096217081389233622050037206544244424882848545876626395309371493803140628221460801922687475159556074181763830453382461703793918448972800759103981 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G008082P05AtanSeries.hi) = N3.frac (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G008082P05AtanShifted.lo = N3.frac (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99128a74a05878b4
  have hBridge21 : q11EdgeS003G008082P05AtanShifted.hi = N3.frac (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e131f7ab9afac6ba
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G008082P05AtanSeries.lo) = q11EdgeS003G008082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G008082P05AtanSeries.hi) = q11EdgeS003G008082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G008082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_cb36b1ea519eb624 : q11EdgeS003G008082P05AtanPositive.lo = N3.frac (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cafd7489adad4cd : q11EdgeS003G008082P05AtanPositive.hi = N3.frac (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G008082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G008082P05AtanPositive_exact : atanP q11EdgeS003G008082P05AtanMagnitude = q11EdgeS003G008082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G008082P05AtanMagnitude q11EdgeS003G008082P05AtanReduced q11EdgeS003G008082P05AtanShifted q11EdgeS003G008082P05AtanPositive
    q11EdgeS003G008082P05AtanReduced_exact q11EdgeS003G008082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05AtanMagnitude = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2290927450000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290927449999999 rfl
  have hInt7 : (1 : Int) * 2290927450000000 < (15211396941984157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12920469491984156 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G008082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G008082P05AtanShifted.lo = N3.frac (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_99128a74a05878b4
  have hBridge24 : q11EdgeS003G008082P05AtanShifted.hi = N3.frac (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e131f7ab9afac6ba
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2204118363314685846227970430882261655035344214679525947396513718855053443239263143475924803225712041960545832653189003806024882823644131528932686632246153656035627251483316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P05AtanShifted.hi) = N3.frac (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2204118363301145716171813742185711551373762961162615459288271717030081840949909670462741920503689839606219435600514131679948508436598451860767634965578260587988351984418909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P05AtanShifted.lo) = N3.frac (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G008082P05AtanPositive.lo = N3.frac (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb36b1ea519eb624
  have hBridge46 : q11EdgeS003G008082P05AtanPositive.hi = N3.frac (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cafd7489adad4cd
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G008082P05AtanShifted.hi) = q11EdgeS003G008082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G008082P05AtanShifted.lo) = q11EdgeS003G008082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G008082P05AtanValue_exact : atanI q11EdgeS003G008082P05AtanArgument = q11EdgeS003G008082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G008082P05AtanArgument q11EdgeS003G008082P05AtanMagnitude q11EdgeS003G008082P05AtanPositive q11EdgeS003G008082P05AtanValue
    q11EdgeS003G008082P05AtanMagnitude_exact q11EdgeS003G008082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05AtanArgument = N3.frac (15211396941984157) (2290927450000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2290927450000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290927449999999 rfl
  have hInt7 : (0 : Int) * 2290927450000000 ≤ (15211396941984157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15211396941984157 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G008082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G008082P05AtanPositive.lo = N3.frac (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb36b1ea519eb624
  have hBridge10 : q11EdgeS003G008082P05AtanPositive.hi = N3.frac (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8cafd7489adad4cd
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1562751027409 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1855678800752843447723276529043691990519465985455666749844404583854086155709964877396815400173452729876976953057682149838673470506666458144332812899717545672957197164899991552 rfl
  have hInt13 : (20957254615145811083744998196983136801894088599252400610491268607817563710945438509132681144474175309526130993344664090604204332636087963878171085346368790487449292480662695377 : Int) * 1099511627776 < ((1562751027409 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12889309192515327605751136460316228390640398110945318594383081383734948530194891655074874730708582546009192115594912190022345661604274294864385539626626646327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G008082P05AtanPositive.lo) = N3.frac (1562751027409) 1099511627776 := root129_rdn_cert (1562751027409 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1562751027411 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1998221326889684223582080157650796329310398544548738391488141589616390644488796761934731149717768875602550814767247076169423326338115727976667621414895142813317128443444330495 rfl
  have hInt17 : (20957254615159351213874879825646027760823041917716110700505309930124540239955929411983809200625721794542815841051749139109711552366396615245641232673591387320540159510358823471 : Int) * 1099511627776 ≤ (1562751027411 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12746766666378486829892332831709124051849465551852246952739344377972644041416059770536958981164266400283618253885347263691595805772825025032050731111449049186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G008082P05AtanPositive.hi) = N3.frac (1562751027411) 1099511627776 := root129_rup_cert (1562751027411 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G008082P05AtanValue.lo = N3.frac (1562751027409) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G008082P05AtanValue.hi = N3.frac (1562751027411) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1562751027409 : Int) * 1099511627776 = (1562751027409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G008082P05AtanPositive.lo) = q11EdgeS003G008082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1562751027411 : Int) * 1099511627776 = (1562751027411 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G008082P05AtanPositive.hi) = q11EdgeS003G008082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G008082P05 : EV := ⟨⟨((-604791210909 : Rat) / 1099511627776), ((-302395605453 : Rat) / 549755813888)⟩, ⟨((57822749489 : Rat) / 137438953472), ((462581995913 : Rat) / 1099511627776)⟩, ⟨((1562751027409 : Rat) / 1099511627776), ((1562751027411 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G008082P05AtU_exact : edge q11EdgeS003G008082P05U q11EdgeS003G008082Y = q11EdgeS003G008082P05 := by
  refine q11Edge082_exact q11EdgeS003G008082P05U q11EdgeS003G008082Y q11EdgeS003G008082P05LogArgument q11EdgeS003G008082P05AtanArgument q11EdgeS003G008082P05LogValue q11EdgeS003G008082P05AtanValue q11EdgeS003G008082P05
    q11EdgeS003G008082P05LogArgument_exact q11EdgeS003G008082P05AtanArgument_exact q11EdgeS003G008082P05LogValue_exact q11EdgeS003G008082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G008082P05U = N3.frac (15211396941984157) (10100081016402500) := rfl
  have hBridge5 : q11EdgeS003G008082Y = N3.frac (916370980000) (4040032406561) := rfl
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
  have hInt17 : 0 < (10100081016402500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10100081016402499 rfl
  have hInt18 : (0 : Int) * 10100081016402500 ≤ (15211396941984157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15211396941984157 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G008082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (4040032406561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4040032406560 rfl
  have hInt22 : (0 : Int) * 4040032406561 ≤ (916370980000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 916370980000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G008082P05LogValue.lo = N3.frac (57822749489) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G008082P05LogValue.hi = N3.frac (462581995913) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (57822749489 : Int) * (137438953472 : Int) = (57822749489 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) = N3.frac (57822749489) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (462581995913 : Int) * (1099511627776 : Int) = (462581995913 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) = N3.frac (462581995913) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G008082P05AtanValue.lo = N3.frac (1562751027409) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G008082P05AtanValue.hi = N3.frac (1562751027411) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((57822749489 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79616203983 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) - (1 : Rat)) = N3.frac (-79616203983) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1388144564876773666324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (15211396941984157 : Int) * (-79616203983 : Int) * (1388144564876773666324480000 : Int) = (-1211073681799393060466297331 : Int) * 10100081016402500 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1211073681799393060466297331) (1388144564876773666324480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (916370980000 : Int) * (1562751027409 : Int) * (138814456487677366632448 : Int) = (44751865327587255963125 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.lo) = N3.frac (44751865327587255963125) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1388144564876773666324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1388144564876773666324480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1211073681799393060466297331 : Int) * 138814456487677366632448 + (44751865327587255963125 : Int) * 1388144564876773666324480000) * (1388144564876773666324480000 : Int) = (-763555028523520500835047331 : Int) * 1388144564876773666324480000 * 138814456487677366632448 := rfl
  have hBridge57 : ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.lo)) = N3.frac (-763555028523520500835047331) (1388144564876773666324480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((462581995913 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-636929631863 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) - (1 : Rat)) = N3.frac (-636929631863) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (10100081016402500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (15211396941984157 : Int) * (-636929631863 : Int) * (11105156519014189330595840000 : Int) = (-9688589454379933086788394491 : Int) * 10100081016402500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) - (1 : Rat))) = N3.frac (-9688589454379933086788394491) (11105156519014189330595840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (4040032406561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (916370980000 : Int) * (1562751027411 : Int) * (138814456487677366632448 : Int) = (44751865327644529149375 : Int) * 4040032406561 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.hi) = N3.frac (44751865327644529149375) (138814456487677366632448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (138814456487677366632448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11105156519014189330595840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9688589454379933086788394491 : Int) * 138814456487677366632448 + (44751865327644529149375 : Int) * 11105156519014189330595840000) * (11105156519014189330595840000 : Int) = (-6108440228168370754838394491 : Int) * 11105156519014189330595840000 * 138814456487677366632448 := rfl
  have hBridge77 : ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.hi)) = N3.frac (-6108440228168370754838394491) (11105156519014189330595840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1388144564876773666324480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-604791210909 : Int) * 1388144564876773666324480000 ≤ (-763555028523520500835047331 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124720250256116331938054144 rfl
  have hInt80 : (-763555028523520500835047331 : Int) * 1099511627776 < ((-604791210909 : Int)+1) * 1388144564876773666324480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1263424314620657334386425855 rfl
  have hBridge81 : (rdn ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.lo))) = N3.frac (-604791210909) 1099511627776 := root129_rdn_cert (-604791210909 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11105156519014189330595840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-604791210906 : Int)-1) * 11105156519014189330595840000 < (-6108440228168370754838394491 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 550359515780862794985897983 rfl
  have hInt84 : (-6108440228168370754838394491 : Int) * 1099511627776 ≤ (-604791210906 : Int) * 11105156519014189330595840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10554797003233326535609942016 rfl
  have hBridge85 : (rup ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.hi))) = N3.frac (-604791210906) 1099511627776 := root129_rup_cert (-604791210906 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G008082P05.g.lo = N3.frac (-604791210909) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-604791210909 : Int) * 1099511627776 = (-604791210909 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.lo))) = q11EdgeS003G008082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G008082P05.g.hi = N3.frac (-302395605453) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-604791210906 : Int) * 549755813888 = (-302395605453 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G008082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G008082Y * q11EdgeS003G008082P05AtanValue.hi))) = q11EdgeS003G008082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G008082P05.l.lo = N3.frac (57822749489) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (57822749489 : Int) * 137438953472 = (57822749489 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.lo) = q11EdgeS003G008082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G008082P05.l.hi = N3.frac (462581995913) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (462581995913 : Int) * 1099511627776 = (462581995913 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G008082P05LogValue.hi) = q11EdgeS003G008082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G008082P05.a.lo = N3.frac (1562751027409) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1562751027409 : Int) * 1099511627776 = (1562751027409 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G008082P05AtanValue.lo = q11EdgeS003G008082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G008082P05.a.hi = N3.frac (1562751027411) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1562751027411 : Int) * 1099511627776 = (1562751027411 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G008082P05AtanValue.hi = q11EdgeS003G008082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G008082P05_exact : edge (q11EdgeS003G008082X - pinnedEdge 5) q11EdgeS003G008082Y = q11EdgeS003G008082P05 := by
  rw [q11EdgeS003G008082P05U_exact]
  exact q11EdgeS003G008082P05AtU_exact

end Li2Lean.P0.Q11Data
end
