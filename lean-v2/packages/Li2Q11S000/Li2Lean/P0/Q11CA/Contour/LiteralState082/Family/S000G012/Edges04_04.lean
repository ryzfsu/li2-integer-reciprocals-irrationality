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
def q11EdgeS000G012082P04U : Rat := ((2070396563089805256931 : Rat) / 1250114904365912845000)
def q11EdgeS000G012082P04LogArgument : Rat := ((4287295140935682397667238640478442923538761 : Rat) / 1562787274117795418332975970135994025000000)
def q11EdgeS000G012082P04AtanArgument : Rat := ((2070396563089805256931 : Rat) / 27444716825000000000)
theorem q11EdgeS000G012082P04U_exact : q11EdgeS000G012082X - pinnedEdge 4 = q11EdgeS000G012082P04U := by
  have hBridge1 : q11EdgeS000G012082X = N3.frac (3007982741364239890681) (1250114904365912845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007982741364239890681 : Int) * 32 - (24 : Int) * 1250114904365912845000) * (1250114904365912845000 : Int) = (2070396563089805256931 : Int) * 1250114904365912845000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G012082X - pinnedEdge 4) = N3.frac (2070396563089805256931) (1250114904365912845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G012082P04U = N3.frac (2070396563089805256931) (1250114904365912845000) := rfl
  have hInt9 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2070396563089805256931 : Int) * 1250114904365912845000 = (2070396563089805256931 : Int) * 1250114904365912845000 := rfl
  have hBridge12 : (q11EdgeS000G012082X - pinnedEdge 4) = q11EdgeS000G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G012082P04LogArgument_exact : q11EdgeS000G012082P04U ^ 2 + q11EdgeS000G012082Y ^ 2 = q11EdgeS000G012082P04LogArgument := by
  have hBridge1 : q11EdgeS000G012082P04U = N3.frac (2070396563089805256931) (1250114904365912845000) := rfl
  have hInt2 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2070396563089805256931 : Int) * (2070396563089805256931 : Int) * (1562787274117795418332975970135994025000000 : Int) = (4286541928454077959586613640478442923538761 : Int) * 1250114904365912845000 * 1250114904365912845000 := rfl
  have hBridge6 : (q11EdgeS000G012082P04U * q11EdgeS000G012082P04U) = N3.frac (4286541928454077959586613640478442923538761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04U ^ 2) = (q11EdgeS000G012082P04U * q11EdgeS000G012082P04U) := pow_two q11EdgeS000G012082P04U
  have hBridge8 : (q11EdgeS000G012082P04U ^ 2) = N3.frac (4286541928454077959586613640478442923538761) (1562787274117795418332975970135994025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt10 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5488943365000000 : Int) * (5488943365000000 : Int) * (62511490964711816733319038805439761 : Int) = (30128499264177523225000000000000 : Int) * 250022980873182569 * 250022980873182569 := rfl
  have hBridge14 : (q11EdgeS000G012082Y * q11EdgeS000G012082Y) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G012082Y ^ 2) = (q11EdgeS000G012082Y * q11EdgeS000G012082Y) := pow_two q11EdgeS000G012082Y
  have hBridge16 : (q11EdgeS000G012082Y ^ 2) = N3.frac (30128499264177523225000000000000) (62511490964711816733319038805439761) := hBridge15.trans hBridge14
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62511490964711816733319038805439761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4286541928454077959586613640478442923538761 : Int) * 62511490964711816733319038805439761 + (30128499264177523225000000000000 : Int) * 1562787274117795418332975970135994025000000) * (1562787274117795418332975970135994025000000 : Int) = (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 * 62511490964711816733319038805439761 := rfl
  have hBridge21 : ((q11EdgeS000G012082P04U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G012082P04LogArgument = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := rfl
  have hInt23 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 = (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 := rfl
  have hBridge26 : ((q11EdgeS000G012082P04U ^ 2) + (q11EdgeS000G012082Y ^ 2)) = q11EdgeS000G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G012082P04AtanArgument_exact : q11EdgeS000G012082P04U / q11EdgeS000G012082Y = q11EdgeS000G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS000G012082P04U = N3.frac (2070396563089805256931) (1250114904365912845000) := rfl
  have hBridge2 : q11EdgeS000G012082Y = N3.frac (5488943365000000) (250022980873182569) := rfl
  have hInt3 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5488943365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2070396563089805256931 : Int) * 250022980873182569 * (27444716825000000000 : Int) = (2070396563089805256931 : Int) * 1250114904365912845000 * (5488943365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G012082P04U / q11EdgeS000G012082Y) = N3.frac (2070396563089805256931) (27444716825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G012082P04AtanArgument = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hInt10 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2070396563089805256931 : Int) * 27444716825000000000 = (2070396563089805256931 : Int) * 27444716825000000000 := rfl
  have hBridge13 : (q11EdgeS000G012082P04U / q11EdgeS000G012082Y) = q11EdgeS000G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G012082P04LogK : Int := 2
def q11EdgeS000G012082P04LogDown : Rat := ((754090293867 : Rat) / 1099511627776)
def q11EdgeS000G012082P04LogUp : Rat := ((188522573467 : Rat) / 274877906944)
def q11EdgeS000G012082P04LogY : Rat := ((-345421333909 : Rat) / 1853601921643)
theorem q11EdgeS000G012082P04LogK_exact : logRed q11EdgeS000G012082P04LogArgument = q11EdgeS000G012082P04LogK := by
  have hBridge1 : q11EdgeS000G012082P04LogArgument = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := rfl
  have hInt2 : (1562787274117795418332975970135994025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (408459394210438906736335856273643220582841 : Int) * 4287295140935682397667238640478442923538761 + (-1120553004922889535548503713410517970136427 : Int) * 1562787274117795418332975970135994025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G012082P04LogArgument.num = (4287295140935682397667238640478442923538761 : Int) ∧ q11EdgeS000G012082P04LogArgument.den = (1562787274117795418332975970135994025000000 : Nat) := N3.canonical hInt2 (408459394210438906736335856273643220582841) (-1120553004922889535548503713410517970136427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4287295140935682397667238640478442923538761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4287295140935682397667238640478442923538761 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4287295140935682397667238640478442923538761 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1562787274117795418332975970135994025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1562787274117795418332975970135994025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1562787274117795418332975970135994025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3125574548235590836665951940271988050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4287295140935682397667238640478442923538761 : Int) * 1 * (3125574548235590836665951940271988050000000 : Int) = (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (4287295140935682397667238640478442923538761) (3125574548235590836665951940271988050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3125574548235590836665951940271988050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3125574548235590836665951940271988049999999 rfl
  have hInt41 : (4 : Int) * 3125574548235590836665951940271988050000000 < (4287295140935682397667238640478442923538761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359587229864683846337908160347376570616282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G012082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4287295140935682397667238640478442923538761 : Int) - (Nat.log2 1562787274117795418332975970135994025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G012082P04LogArgument (1) he hBridge42
theorem q11EdgeS000G012082P04LogDown_exact : rdn (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK) = q11EdgeS000G012082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogArgument = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287295140935682397667238640478442923538761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK) = N3.frac (4287295140935682397667238640478442923538761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (754090293867 : Int) * 6251149096471181673331903880543976100000000 ≤ (4287295140935682397667238640478442923538761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1942564040855908473493421232386834640225536 rfl
  have hInt18 : (4287295140935682397667238640478442923538761 : Int) * 1099511627776 < ((754090293867 : Int)+1) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4308585055615273199838482648157141459774463 rfl
  have hBridge19 : (rdn (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK)) = N3.frac (754090293867) 1099511627776 := root129_rdn_cert (754090293867 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P04LogDown = N3.frac (754090293867) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754090293867 : Int) * 1099511627776 = (754090293867 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK)) = q11EdgeS000G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P04LogUp_exact : rup (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK) = q11EdgeS000G012082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G012082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS000G012082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogArgument = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := rfl
  have hInt10 : (1562787274117795418332975970135994025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6251149096471181673331903880543976100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4287295140935682397667238640478442923538761 : Int) * 1 * (6251149096471181673331903880543976100000000 : Int) = (4287295140935682397667238640478442923538761 : Int) * 1562787274117795418332975970135994025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK) = N3.frac (4287295140935682397667238640478442923538761) (6251149096471181673331903880543976100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6251149096471181673331903880543976100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((754090293868 : Int)-1) * 6251149096471181673331903880543976100000000 < (4287295140935682397667238640478442923538761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1942564040855908473493421232386834640225535 rfl
  have hInt18 : (4287295140935682397667238640478442923538761 : Int) * 1099511627776 ≤ (754090293868 : Int) * 6251149096471181673331903880543976100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308585055615273199838482648157141459774464 rfl
  have hBridge19 : (rup (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK)) = N3.frac (754090293868) 1099511627776 := root129_rup_cert (754090293868 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G012082P04LogUp = N3.frac (188522573467) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (754090293868 : Int) * 274877906944 = (188522573467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G012082P04LogArgument / pow2z q11EdgeS000G012082P04LogK)) = q11EdgeS000G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G012082P04LogY_exact : logCoordinate q11EdgeS000G012082P04LogDown = q11EdgeS000G012082P04LogY := by
  have hBridge1 : q11EdgeS000G012082P04LogDown = N3.frac (754090293867) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((754090293867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-345421333909 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G012082P04LogDown - (1 : Rat)) = N3.frac (-345421333909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((754090293867 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1853601921643 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G012082P04LogDown + (1 : Rat)) = N3.frac (1853601921643) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-345421333909 : Int) * 1099511627776 * (1853601921643 : Int) = (-345421333909 : Int) * 1099511627776 * (1853601921643 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G012082P04LogDown - (1 : Rat)) / (q11EdgeS000G012082P04LogDown + (1 : Rat))) = N3.frac (-345421333909) (1853601921643) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G012082P04LogDown = ((q11EdgeS000G012082P04LogDown - (1 : Rat)) / (q11EdgeS000G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G012082P04LogDown = N3.frac (-345421333909) (1853601921643) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt23 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-345421333909 : Int) * 1853601921643 = (-345421333909 : Int) * 1853601921643 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G012082P04LogDown = q11EdgeS000G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G012082P04LogH0 : Rat := ((1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692 : Rat) / 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785)
def q11EdgeS000G012082P04LogH1 : Rat := ((164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747 : Rat) / 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465)
def q11EdgeS000G012082P04LogH2 : Rat := ((28824723032353067649579083143745591590250550506653647926593725798443728385632 : Rat) / 140540684704420444381460673918084774349853482308582666348203642792651769316785)
def q11EdgeS000G012082P04LogH3 : Rat := ((1201157773547675423524100165560299899678530656469055 : Rat) / 8180862978007514447742918918557882792017868841875493)
def q11EdgeS000G012082P04LogH4 : Rat := ((38868084004380101288996468 : Rat) / 340148168307943608870125451)
def q11EdgeS000G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P04LogP1 : Rat := ((119315897919472873220281 : Rat) / 3435840083918622311819449)
def q11EdgeS000G012082P04LogP2 : Rat := ((14236283496330071116320576802072936923149718961 : Rat) / 11804997082261925610018642018121042989924774663601)
def q11EdgeS000G012082P04LogP3 : Rat := ((1698614948400795133666659171169406265203397429943303937581588195448041 : Rat) / 40560082165777906026395576888336154213521928516185473693565264875224175849)
def q11EdgeS000G012082P04LogP4 : Rat := ((202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521 : Rat) / 139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201)
def q11EdgeS000G012082P04LogP5 : Rat := ((24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401 : Rat) / 478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249)
def q11EdgeS000G012082P04LogP6 : Rat := ((2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681 : Rat) / 1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801)
theorem q11EdgeS000G012082P04LogH6_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 6 0 = q11EdgeS000G012082P04LogH6 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G012082P04LogH5_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 5 1 = q11EdgeS000G012082P04LogH5 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3435840083918622311819449 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH6)) = q11EdgeS000G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 5 0 q11EdgeS000G012082P04LogH6 q11EdgeS000G012082P04LogH5 q11EdgeS000G012082P04LogH6_exact hBridge32
theorem q11EdgeS000G012082P04LogH4_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 4 2 = q11EdgeS000G012082P04LogH4 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH4 = N3.frac (38868084004380101288996468) (340148168307943608870125451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37794240923104845430013939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (1 : Int) * (37794240923104845430013939 : Int) = (119315897919472873220281 : Int) * 3435840083918622311819449 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH5) = N3.frac (119315897919472873220281) (37794240923104845430013939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37794240923104845430013939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (340148168307943608870125451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37794240923104845430013939 + (119315897919472873220281 : Int) * 9) * (340148168307943608870125451 : Int) = (38868084004380101288996468 : Int) * 9 * 37794240923104845430013939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH5)) = N3.frac (38868084004380101288996468) (340148168307943608870125451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (340148168307943608870125451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (340148168307943608870125451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38868084004380101288996468 : Int) * 340148168307943608870125451 = (38868084004380101288996468 : Int) * 340148168307943608870125451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH5)) = q11EdgeS000G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 4 1 q11EdgeS000G012082P04LogH5 q11EdgeS000G012082P04LogH4 q11EdgeS000G012082P04LogH5_exact hBridge32
theorem q11EdgeS000G012082P04LogH3_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 3 3 = q11EdgeS000G012082P04LogH3 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH3 = N3.frac (1201157773547675423524100165560299899678530656469055) (8180862978007514447742918918557882792017868841875493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH4 = N3.frac (38868084004380101288996468) (340148168307943608870125451) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (340148168307943608870125451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1168694711143930635391845559793983256002552691696499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (38868084004380101288996468 : Int) * (1168694711143930635391845559793983256002552691696499 : Int) = (4637580343392112590322086538045234810853994967508 : Int) * 3435840083918622311819449 * 340148168307943608870125451 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH4) = N3.frac (4637580343392112590322086538045234810853994967508) (1168694711143930635391845559793983256002552691696499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1168694711143930635391845559793983256002552691696499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8180862978007514447742918918557882792017868841875493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1168694711143930635391845559793983256002552691696499 + (4637580343392112590322086538045234810853994967508 : Int) * 7) * (8180862978007514447742918918557882792017868841875493 : Int) = (1201157773547675423524100165560299899678530656469055 : Int) * 7 * 1168694711143930635391845559793983256002552691696499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH4)) = N3.frac (1201157773547675423524100165560299899678530656469055) (8180862978007514447742918918557882792017868841875493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8180862978007514447742918918557882792017868841875493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8180862978007514447742918918557882792017868841875493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1201157773547675423524100165560299899678530656469055 : Int) * 8180862978007514447742918918557882792017868841875493 = (1201157773547675423524100165560299899678530656469055 : Int) * 8180862978007514447742918918557882792017868841875493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH4)) = q11EdgeS000G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 3 2 q11EdgeS000G012082P04LogH4 q11EdgeS000G012082P04LogH3 q11EdgeS000G012082P04LogH4_exact hBridge32
theorem q11EdgeS000G012082P04LogH2_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 2 4 = q11EdgeS000G012082P04LogH2 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH2 = N3.frac (28824723032353067649579083143745591590250550506653647926593725798443728385632) (140540684704420444381460673918084774349853482308582666348203642792651769316785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH3 = N3.frac (1201157773547675423524100165560299899678530656469055) (8180862978007514447742918918557882792017868841875493) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8180862978007514447742918918557882792017868841875493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28108136940884088876292134783616954869970696461716533269640728558530353863357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (1201157773547675423524100165560299899678530656469055 : Int) * (28108136940884088876292134783616954869970696461716533269640728558530353863357 : Int) = (143317218293795754657389672025727344055970808987422931390599447982674904455 : Int) * 3435840083918622311819449 * 8180862978007514447742918918557882792017868841875493 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH3) = N3.frac (143317218293795754657389672025727344055970808987422931390599447982674904455) (28108136940884088876292134783616954869970696461716533269640728558530353863357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28108136940884088876292134783616954869970696461716533269640728558530353863357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140540684704420444381460673918084774349853482308582666348203642792651769316785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28108136940884088876292134783616954869970696461716533269640728558530353863357 + (143317218293795754657389672025727344055970808987422931390599447982674904455 : Int) * 5) * (140540684704420444381460673918084774349853482308582666348203642792651769316785 : Int) = (28824723032353067649579083143745591590250550506653647926593725798443728385632 : Int) * 5 * 28108136940884088876292134783616954869970696461716533269640728558530353863357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH3)) = N3.frac (28824723032353067649579083143745591590250550506653647926593725798443728385632) (140540684704420444381460673918084774349853482308582666348203642792651769316785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140540684704420444381460673918084774349853482308582666348203642792651769316785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140540684704420444381460673918084774349853482308582666348203642792651769316785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28824723032353067649579083143745591590250550506653647926593725798443728385632 : Int) * 140540684704420444381460673918084774349853482308582666348203642792651769316785 = (28824723032353067649579083143745591590250550506653647926593725798443728385632 : Int) * 140540684704420444381460673918084774349853482308582666348203642792651769316785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH3)) = q11EdgeS000G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 2 3 q11EdgeS000G012082P04LogH3 q11EdgeS000G012082P04LogH2 q11EdgeS000G012082P04LogH3_exact hBridge32
theorem q11EdgeS000G012082P04LogH1_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 1 5 = q11EdgeS000G012082P04LogH1 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH1 = N3.frac (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747) (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH2 = N3.frac (28824723032353067649579083143745591590250550506653647926593725798443728385632) (140540684704420444381460673918084774349853482308582666348203642792651769316785) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140540684704420444381460673918084774349853482308582666348203642792651769316785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (28824723032353067649579083143745591590250550506653647926593725798443728385632 : Int) * (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) = (3439247710885317193647695854145188114188961983004919595960137339365153038943310372079689893251402592 : Int) * 3435840083918622311819449 * 140540684704420444381460673918084774349853482308582666348203642792651769316785 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH2) = N3.frac (3439247710885317193647695854145188114188961983004919595960137339365153038943310372079689893251402592) (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 + (3439247710885317193647695854145188114188961983004919595960137339365153038943310372079689893251402592 : Int) * 3) * (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) = (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747 : Int) * 3 * 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH2)) = N3.frac (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747) (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747 : Int) * 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 = (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747 : Int) * 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH2)) = q11EdgeS000G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 1 4 q11EdgeS000G012082P04LogH2 q11EdgeS000G012082P04LogH1 q11EdgeS000G012082P04LogH2_exact hBridge32
theorem q11EdgeS000G012082P04LogH0_exact : hsum (q11EdgeS000G012082P04LogY ^ 2) 0 6 = q11EdgeS000G012082P04LogH0 := by
  have hBridge1 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt2 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge6 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge8 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G012082P04LogH0 = N3.frac (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692) (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G012082P04LogH1 = N3.frac (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747) (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465) := rfl
  have hInt19 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (119315897919472873220281 : Int) * (164397687020490843453100265724026963067998591176883679143991544430438994797827582613404565728253119747 : Int) * (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) = (19615257642734336002392448230376717119671000396558104282669028596504382538761624267532083741014181312799322487172448601988907 : Int) * 3435840083918622311819449 * 482875317928816578778357709609645324861428887581636278644094221273221525276652816723974627505005151465 := rfl
  have hBridge23 : ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH1) = N3.frac (19615257642734336002392448230376717119671000396558104282669028596504382538761624267532083741014181312799322487172448601988907) (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 + (19615257642734336002392448230376717119671000396558104282669028596504382538761624267532083741014181312799322487172448601988907 : Int) * 1) * (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) = (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692 : Int) * 1 * 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH1)) = N3.frac (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692) (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692 : Int) * 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 = (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692 : Int) * 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G012082P04LogY ^ 2) * q11EdgeS000G012082P04LogH1)) = q11EdgeS000G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 0 5 q11EdgeS000G012082P04LogH1 q11EdgeS000G012082P04LogH0 q11EdgeS000G012082P04LogH1_exact hBridge32
theorem q11EdgeS000G012082P04LogP0_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P04LogP0 := by
  have hBridge1 : q11EdgeS000G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G012082P04LogP1_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P04LogP1 := by
  have hBridge1 : q11EdgeS000G012082P04LogP1 = N3.frac (119315897919472873220281) (3435840083918622311819449) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (119315897919472873220281 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP0 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (119315897919472873220281 : Int) * 3435840083918622311819449 = (119315897919472873220281 : Int) * 3435840083918622311819449 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP0 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 0 q11EdgeS000G012082P04LogP0 q11EdgeS000G012082P04LogP1 q11EdgeS000G012082P04LogP0_exact hBridge19
theorem q11EdgeS000G012082P04LogP2_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P04LogP2 := by
  have hBridge1 : q11EdgeS000G012082P04LogP2 = N3.frac (14236283496330071116320576802072936923149718961) (11804997082261925610018642018121042989924774663601) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP1 = N3.frac (119315897919472873220281) (3435840083918622311819449) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11804997082261925610018642018121042989924774663601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (119315897919472873220281 : Int) * (119315897919472873220281 : Int) * (11804997082261925610018642018121042989924774663601 : Int) = (14236283496330071116320576802072936923149718961 : Int) * 3435840083918622311819449 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP1 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (14236283496330071116320576802072936923149718961) (11804997082261925610018642018121042989924774663601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11804997082261925610018642018121042989924774663601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11804997082261925610018642018121042989924774663601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14236283496330071116320576802072936923149718961 : Int) * 11804997082261925610018642018121042989924774663601 = (14236283496330071116320576802072936923149718961 : Int) * 11804997082261925610018642018121042989924774663601 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP1 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 1 q11EdgeS000G012082P04LogP1 q11EdgeS000G012082P04LogP2 q11EdgeS000G012082P04LogP1_exact hBridge19
theorem q11EdgeS000G012082P04LogP3_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P04LogP3 := by
  have hBridge1 : q11EdgeS000G012082P04LogP3 = N3.frac (1698614948400795133666659171169406265203397429943303937581588195448041) (40560082165777906026395576888336154213521928516185473693565264875224175849) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP2 = N3.frac (14236283496330071116320576802072936923149718961) (11804997082261925610018642018121042989924774663601) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (11804997082261925610018642018121042989924774663601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40560082165777906026395576888336154213521928516185473693565264875224175849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14236283496330071116320576802072936923149718961 : Int) * (119315897919472873220281 : Int) * (40560082165777906026395576888336154213521928516185473693565264875224175849 : Int) = (1698614948400795133666659171169406265203397429943303937581588195448041 : Int) * 11804997082261925610018642018121042989924774663601 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP2 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (1698614948400795133666659171169406265203397429943303937581588195448041) (40560082165777906026395576888336154213521928516185473693565264875224175849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40560082165777906026395576888336154213521928516185473693565264875224175849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40560082165777906026395576888336154213521928516185473693565264875224175849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1698614948400795133666659171169406265203397429943303937581588195448041 : Int) * 40560082165777906026395576888336154213521928516185473693565264875224175849 = (1698614948400795133666659171169406265203397429943303937581588195448041 : Int) * 40560082165777906026395576888336154213521928516185473693565264875224175849 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP2 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 2 q11EdgeS000G012082P04LogP2 q11EdgeS000G012082P04LogP3 q11EdgeS000G012082P04LogP2_exact hBridge19
theorem q11EdgeS000G012082P04LogP4_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P04LogP4 := by
  have hBridge1 : q11EdgeS000G012082P04LogP4 = N3.frac (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521) (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP3 = N3.frac (1698614948400795133666659171169406265203397429943303937581588195448041) (40560082165777906026395576888336154213521928516185473693565264875224175849) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (40560082165777906026395576888336154213521928516185473693565264875224175849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1698614948400795133666659171169406265203397429943303937581588195448041 : Int) * (119315897919472873220281 : Int) * (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 : Int) = (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521 : Int) * 40560082165777906026395576888336154213521928516185473693565264875224175849 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP3 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521) (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521 : Int) * 139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 = (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521 : Int) * 139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP3 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 3 q11EdgeS000G012082P04LogP3 q11EdgeS000G012082P04LogP4 q11EdgeS000G012082P04LogP3_exact hBridge19
theorem q11EdgeS000G012082P04LogP5_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P04LogP5 := by
  have hBridge1 : q11EdgeS000G012082P04LogP5 = N3.frac (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401) (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP4 = N3.frac (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521) (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202671767787879953987670794486931932756321349056315714232234694090190833453682609773282919521 : Int) * (119315897919472873220281 : Int) * (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 : Int) = (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401 : Int) * 139357956112212576848010883004226644981653358609418839435525027784479516674358677265216342714287201 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP4 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401) (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401 : Int) * 478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 = (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401 : Int) * 478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP4 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 4 q11EdgeS000G012082P04LogP4 q11EdgeS000G012082P04LogP5 q11EdgeS000G012082P04LogP4_exact hBridge19
theorem q11EdgeS000G012082P04LogP6_exact : (q11EdgeS000G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P04LogP6 := by
  have hBridge1 : q11EdgeS000G012082P04LogP6 = N3.frac (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681) (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801) := rfl
  have hBridge2 : q11EdgeS000G012082P04LogP5 = N3.frac (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401) (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249) := rfl
  have hBridge3 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hInt4 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge8 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge10 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge9.trans hBridge8
  have hInt11 : (478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24181963956537795086913243337144394464214139630177865766356420491525823426878525941203606799815908954270188628005401 : Int) * (119315897919472873220281 : Int) * (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 : Int) = (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681 : Int) * 478811651623312145165347621091726702228594382569567870758184928319933003760547733699217489975975722355148471121221443572249 * 3435840083918622311819449 := rfl
  have hBridge15 : (q11EdgeS000G012082P04LogP5 * (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681) (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681 : Int) * 1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 = (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681 : Int) * 1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 := rfl
  have hBridge19 : (q11EdgeS000G012082P04LogP5 * (q11EdgeS000G012082P04LogY ^ 2)) = q11EdgeS000G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04LogY ^ 2) 5 q11EdgeS000G012082P04LogP5 q11EdgeS000G012082P04LogP6 q11EdgeS000G012082P04LogP5_exact hBridge19
def q11EdgeS000G012082P04LogPositive : QI := ⟨((277402684989 : Rat) / 274877906944), ((1109610741447 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P04LogPositive_exact : logPos q11EdgeS000G012082P04LogArgument q11EdgeS000G012082P04LogK = q11EdgeS000G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G012082P04LogArgument q11EdgeS000G012082P04LogK q11EdgeS000G012082P04LogDown q11EdgeS000G012082P04LogUp q11EdgeS000G012082P04LogY q11EdgeS000G012082P04LogH0 q11EdgeS000G012082P04LogP6 q11EdgeS000G012082P04LogPositive
    q11EdgeS000G012082P04LogDown_exact q11EdgeS000G012082P04LogUp_exact q11EdgeS000G012082P04LogY_exact q11EdgeS000G012082P04LogH0_exact q11EdgeS000G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04LogDown = N3.frac (754090293867) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G012082P04LogUp = N3.frac (188522573467) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G012082P04LogY = N3.frac (-345421333909) (1853601921643) := rfl
  have hBridge7 : q11EdgeS000G012082P04LogH0 = N3.frac (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692) (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785) := rfl
  have hBridge8 : q11EdgeS000G012082P04LogP6 = N3.frac (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681) (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (754090293867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754090293866 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1853601921643 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1853601921642 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-345421333909 : Int) * 1 < (0 : Int) * 1853601921643 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345421333908 rfl
  have hBridge16 : q11EdgeS000G012082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G012082P04LogY) = N3.frac (345421333909) (1853601921643) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-345421333909) (1853601921643))
  have hInt18 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-345421333909 : Int) * (1678697630517510919000321955313209740341750536000110776459779805225072240569059521535320686507770059273388774922204750579831692 : Int) * (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) = (-579857974763236247623563662604747998397138999669273989776502857009264661308251885162347783191595552767265945940375332648502104243352444028 : Int) * 1853601921643 * 1659082372874776582997929507082833023222079535603552672177110776628567858030297897267788602766755877960589452435032301977842785 := rfl
  have hBridge22 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0) = N3.frac (-579857974763236247623563662604747998397138999669273989776502857009264661308251885162347783191595552767265945940375332648502104243352444028) (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-579857974763236247623563662604747998397138999669273989776502857009264661308251885162347783191595552767265945940375332648502104243352444028 : Int) * (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) = (-1159715949526472495247127325209495996794277999338547979553005714018529322616503770324695566383191105534531891880750665297004208486704888056 : Int) * 1 * 3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) = N3.frac (-1159715949526472495247127325209495996794277999338547979553005714018529322616503770324695566383191105534531891880750665297004208486704888056) (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3049398085084014380495744731791137395070672206169483954457536203817130815257044533317391499090808271597289618746829273516750576503623183682565017552660150646043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (345421333909 : Int) * (2885292742930635914424327373910163436512144619463695333412763361730879661059704915008981184415072606792420923269147937559342738152730737681 : Int) * (3049398085084014380495744731791137395070672206169483954457536203817130815257044533317391499090808271597289618746829273516750576503623183682565017552660150646043 : Int) = (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 1853601921643 * 1645120265294654951920111652552881446047643277318792402752129370957590645338629722085108147549272923268138503987564768742353083805576262561274870801 := rfl
  have hBridge32 : ((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) = N3.frac (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029) (3049398085084014380495744731791137395070672206169483954457536203817130815257044533317391499090808271597289618746829273516750576503623183682565017552660150646043) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1853601921643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-345421333909 : Int) * (-345421333909 : Int) * (3435840083918622311819449 : Int) = (119315897919472873220281 : Int) * 1853601921643 * 1853601921643 := rfl
  have hBridge37 : (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) = N3.frac (119315897919472873220281) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G012082P04LogY ^ 2) = (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogY) := pow_two q11EdgeS000G012082P04LogY
  have hBridge39 : (q11EdgeS000G012082P04LogY ^ 2) = N3.frac (119315897919472873220281) (3435840083918622311819449) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3435840083918622311819449 - (119315897919472873220281 : Int) * 1) * (3435840083918622311819449 : Int) = (3316524185999149438599168 : Int) * 1 * 3435840083918622311819449 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2)) = N3.frac (3316524185999149438599168) (3435840083918622311819449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3049398085084014380495744731791137395070672206169483954457536203817130815257044533317391499090808271597289618746829273516750576503623183682565017552660150646043 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3435840083918622311819449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2943502099895799815874992298691781867210040548722713509701858328795073038688250847060171655554574623133553767433963989068377373630431255493793531024084068990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3316524185999149438599168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 3435840083918622311819449 * (2943502099895799815874992298691781867210040548722713509701858328795073038688250847060171655554574623133553767433963989068377373630431255493793531024084068990976 : Int) = (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 3049398085084014380495744731791137395070672206169483954457536203817130815257044533317391499090808271597289618746829273516750576503623183682565017552660150646043 * (3316524185999149438599168 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))) = N3.frac (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029) (2943502099895799815874992298691781867210040548722713509701858328795073038688250847060171655554574623133553767433963989068377373630431255493793531024084068990976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2943502099895799815874992298691781867210040548722713509701858328795073038688250847060171655554574623133553767433963989068377373630431255493793531024084068990976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * (1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 : Int) = (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 1 * 2943502099895799815874992298691781867210040548722713509701858328795073038688250847060171655554574623133553767433963989068377373630431255493793531024084068990976 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2)))) = N3.frac (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029) (1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G012082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G012082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G012082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((188522573467 : Int) * 1099511627776 - (754090293867 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (754090293867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (754090293867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (754090293867 : Int) = (1 : Int) * 1099511627776 * (754090293867 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) / q11EdgeS000G012082P04LogDown) = N3.frac (1) (754090293867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1159715949526472495247127325209495996794277999338547979553005714018529322616503770324695566383191105534531891880750665297004208486704888056 : Int) * 1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 - (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755) * (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) = (-641037667066706937872833524243520483839696399420099938590243788403640960233297593010642702630071624647097461026043224527519775737828508214563727354942678486198063 : Int) * 3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 * 1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) = N3.frac (-641037667066706937872833524243520483839696399420099938590243788403640960233297593010642702630071624647097461026043224527519775737828508214563727354942678486198063) (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G012082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-641037667066706937872833524243520483839696399420099938590243788403640960233297593010642702630071624647097461026043224527519775737828508214563727354942678486198063 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) * (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Int) = (163601488359754397644028807536280133489742386793139584281184725441735150986119886647417920158408168148886433028185918475671335624148081466089898468320436043306383243772464576001 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogK : Rat) * L2.lo)) = N3.frac (163601488359754397644028807536280133489742386793139584281184725441735150986119886647417920158408168148886433028185918475671335624148081466089898468320436043306383243772464576001) (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1159715949526472495247127325209495996794277999338547979553005714018529322616503770324695566383191105534531891880750665297004208486704888056 : Int) * 1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 + (996641667981057687422073135336151659372224428933466846265815217694843535599201076232325755435737101763323889187030417617604410458028757980676589325029 : Int) * 3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755) * (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) = (-641037664764464684836590266298531541213186066270261507753935373529607807358209025776488216533399129590544755952765040505479511041162320056517296419579757145381073 : Int) * 3075278274524714132449259416218991071020945870741330268965260155998397514495984591291315153453552681904814200854573020558907255883742895755 * 1471751049947899907937496149345890933605020274361356754850929164397536519344125423530085827777287311566776883716981994534188686815215627746896765512042034495488 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) = N3.frac (-641037664764464684836590266298531541213186066270261507753935373529607807358209025776488216533399129590544755952765040505479511041162320056517296419579757145381073) (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (754090293867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-641037664764464684836590266298531541213186066270261507753935373529607807358209025776488216533399129590544755952765040505479511041162320056517296419579757145381073 : Int) * 754090293867 + (1 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) * (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) = (-641037664762210482022265708279524636624884307358406407876248716372361398631997616615414221483941444258421068661237485437297876246436868569708928749761719858387153 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 * 754090293867 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) / q11EdgeS000G012082P04LogDown)) = N3.frac (-641037664762210482022265708279524636624884307358406407876248716372361398631997616615414221483941444258421068661237485437297876246436868569708928749761719858387153) (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G012082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-641037664762210482022265708279524636624884307358406407876248716372361398631997616615414221483941444258421068661237485437297876246436868569708928749761719858387153 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640) * (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Int) = (163601488579528305863744647007083918432574161329909693340577909041689212084696014917089054201702608429517583333645062379398023445801244236573752234926204888664873379760015034879 : Int) * 1699872462689824393667808052494504028313798416887367051852823184879154679842464864177249131082766844859627300693114203686987933271574050047665764166408549842288640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) / q11EdgeS000G012082P04LogDown)) + ((q11EdgeS000G012082P04LogK : Rat) * L2.hi)) = N3.frac (163601488579528305863744647007083918432574161329909693340577909041689212084696014917089054201702608429517583333645062379398023445801244236573752234926204888664873379760015034879) (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1109610739956 : Int) * 162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 ≤ (163601488359754397644028807536280133489742386793139584281184725441735150986119886647417920158408168148886433028185918475671335624148081466089898468320436043306383243772464576001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37381101265289610419122438948160952073525204027949644954011442483798848739636290456305221545247745185944412670414605706997908182533255077282767945492192267553540926157174603776 rfl
  have hInt115 : (163601488359754397644028807536280133489742386793139584281184725441735150986119886647417920158408168148886433028185918475671335624148081466089898468320436043306383243772464576001 : Int) * 1099511627776 < ((1109610739956 : Int)+1) * 162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124731369618063088256777834612792572355204655980992677953705612348579031341775535122122010346648201780191308602350954794767145878552832154130669341495927796446459073842825396223 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogK : Rat) * L2.lo))) = N3.frac (1109610739956) 1099511627776 := root129_rdn_cert (1109610739956 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1109610741447 : Int)-1) * 162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 < (163601488579528305863744647007083918432574161329909693340577909041689212084696014917089054201702608429517583333645062379398023445801244236573752234926204888664873379760015034879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133767054422757496041494842722213077124764768098332075239917059557955117077895062742288193227865082650422648899687017475931934237647222317518903965294808588864743238042705199103 rfl
  have hInt119 : (163601488579528305863744647007083918432574161329909693340577909041689212084696014917089054201702608429517583333645062379398023445801244236573752234926204888664873379760015034879 : Int) * 1099511627776 ≤ (1109610741447 : Int) * 162112470883352698675900273560953524428729860008942322907717054832377880081411825578427231891895946966135721272765560501765054061086087231413437286988120064000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28345416460595202634405430838740447303965091910610247667799995274422763003516762836139038664030864315713072373078543025833119823438864913894533321693311475135256761957294800896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) / q11EdgeS000G012082P04LogDown)) + ((q11EdgeS000G012082P04LogK : Rat) * L2.hi))) = N3.frac (1109610741447) 1099511627776 := root129_rup_cert (1109610741447 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G012082P04LogPositive.lo = N3.frac (277402684989) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G012082P04LogPositive.hi = N3.frac (1109610741447) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1109610739956 : Int) * 274877906944 = (277402684989 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogK : Rat) * L2.lo))) = q11EdgeS000G012082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1109610741447 : Int) * 1099511627776 = (1109610741447 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G012082P04LogY * q11EdgeS000G012082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS000G012082P04LogY) * q11EdgeS000G012082P04LogP6) / ((1 : Rat) - (q11EdgeS000G012082P04LogY ^ 2))))) + ((q11EdgeS000G012082P04LogUp - q11EdgeS000G012082P04LogDown) / q11EdgeS000G012082P04LogDown)) + ((q11EdgeS000G012082P04LogK : Rat) * L2.hi))) = q11EdgeS000G012082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G012082P04LogValue : QI := ⟨((277402684989 : Rat) / 274877906944), ((1109610741447 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G012082P04LogValue_exact : logI q11EdgeS000G012082P04LogArgument = q11EdgeS000G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS000G012082P04LogArgument q11EdgeS000G012082P04LogK q11EdgeS000G012082P04LogPositive q11EdgeS000G012082P04LogValue q11EdgeS000G012082P04LogK_exact q11EdgeS000G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04LogArgument = N3.frac (4287295140935682397667238640478442923538761) (1562787274117795418332975970135994025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1562787274117795418332975970135994025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1562787274117795418332975970135994024999999 rfl
  have hInt7 : (0 : Int) * 1562787274117795418332975970135994025000000 < (4287295140935682397667238640478442923538761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4287295140935682397667238640478442923538760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P04LogPositive.lo = N3.frac (277402684989) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G012082P04LogPositive.hi = N3.frac (1109610741447) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G012082P04LogValue.lo = N3.frac (277402684989) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G012082P04LogValue.hi = N3.frac (1109610741447) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (277402684989 : Int) * 274877906944 = (277402684989 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G012082P04LogPositive.lo = q11EdgeS000G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1109610741447 : Int) * 1099511627776 = (1109610741447 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G012082P04LogPositive.hi = q11EdgeS000G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G012082P04AtanMagnitude : Rat := ((2070396563089805256931 : Rat) / 27444716825000000000)
def q11EdgeS000G012082P04AtanReduced : Rat := ((27444716825000000000 : Rat) / 2070396563089805256931)
def q11EdgeS000G012082P04AtanRatio : Rat := ((27444716825000000000 : Rat) / 2070396563089805256931)
def q11EdgeS000G012082P04AtanDown : Rat := ((910930115 : Rat) / 68719476736)
def q11EdgeS000G012082P04AtanUp : Rat := ((14574881841 : Rat) / 1099511627776)
def q11EdgeS000G012082P04AtanIndex : Nat := 0
theorem q11EdgeS000G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G012082P04AtanArgument = q11EdgeS000G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS000G012082P04AtanArgument = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (0 : Int) * 27444716825000000000 ≤ (2070396563089805256931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070396563089805256931 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G012082P04AtanMagnitude = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070396563089805256931 : Int) * 27444716825000000000 = (2070396563089805256931 : Int) * 27444716825000000000 := rfl
  have hBridge11 : q11EdgeS000G012082P04AtanArgument = q11EdgeS000G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS000G012082P04AtanMagnitude = q11EdgeS000G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS000G012082P04AtanMagnitude = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt5 : (1 : Int) * 27444716825000000000 < (2070396563089805256931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042951846264805256930 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27444716825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27444716825000000000 * (2070396563089805256931 : Int) = (27444716825000000000 : Int) * 1 * (2070396563089805256931 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G012082P04AtanMagnitude) = N3.frac (27444716825000000000) (2070396563089805256931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G012082P04AtanReduced = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hInt14 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27444716825000000000 : Int) * 2070396563089805256931 = (27444716825000000000 : Int) * 2070396563089805256931 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G012082P04AtanMagnitude) = q11EdgeS000G012082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G012082P04AtanIndex_exact : atIdx q11EdgeS000G012082P04AtanReduced = q11EdgeS000G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS000G012082P04AtanReduced = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2070396563089805256931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2070396563089805256930 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27444716825000000000 : Int) * 8 < (1 : Int) * 2070396563089805256931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1850838828489805256930 rfl
  have hBridge13 : q11EdgeS000G012082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G012082P04AtanIndex]
theorem q11EdgeS000G012082P04AtanRatio_exact : (q11EdgeS000G012082P04AtanReduced - (q11EdgeS000G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS000G012082P04AtanReduced * ((q11EdgeS000G012082P04AtanIndex : Rat) / 4)) = q11EdgeS000G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS000G012082P04AtanReduced = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G012082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G012082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G012082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27444716825000000000 : Int) * 1 - (0 : Int) * 2070396563089805256931) * (2070396563089805256931 : Int) = (27444716825000000000 : Int) * 2070396563089805256931 * 1 := rfl
  have hBridge16 : (q11EdgeS000G012082P04AtanReduced - ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (27444716825000000000) (2070396563089805256931) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27444716825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2070396563089805256931 * 1 := rfl
  have hBridge22 : (q11EdgeS000G012082P04AtanReduced * ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G012082P04AtanReduced * ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27444716825000000000 : Int) * 1 * (2070396563089805256931 : Int) = (27444716825000000000 : Int) * 2070396563089805256931 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P04AtanReduced - ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P04AtanReduced * ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27444716825000000000) (2070396563089805256931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G012082P04AtanRatio = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hInt35 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2070396563089805256931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27444716825000000000 : Int) * 2070396563089805256931 = (27444716825000000000 : Int) * 2070396563089805256931 := rfl
  have hBridge38 : ((q11EdgeS000G012082P04AtanReduced - ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G012082P04AtanReduced * ((q11EdgeS000G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G012082P04AtanDown_exact : rdn q11EdgeS000G012082P04AtanRatio = q11EdgeS000G012082P04AtanDown := by
  have hBridge1 : q11EdgeS000G012082P04AtanRatio = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hInt2 : 0 < (2070396563089805256931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14574881840 : Int) * 2070396563089805256931 ≤ (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1131107602819833966960 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 < ((14574881840 : Int)+1) * 2070396563089805256931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 939288960269971289970 rfl
  have hBridge5 : (rdn q11EdgeS000G012082P04AtanRatio) = N3.frac (14574881840) 1099511627776 := root129_rdn_cert (14574881840 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14574881840 : Int) * 68719476736 = (910930115 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G012082P04AtanRatio) = q11EdgeS000G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G012082P04AtanUp_exact : rup q11EdgeS000G012082P04AtanRatio = q11EdgeS000G012082P04AtanUp := by
  have hBridge1 : q11EdgeS000G012082P04AtanRatio = N3.frac (27444716825000000000) (2070396563089805256931) := rfl
  have hInt2 : 0 < (2070396563089805256931 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14574881841 : Int)-1) * 2070396563089805256931 < (27444716825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131107602819833966959 rfl
  have hInt4 : (27444716825000000000 : Int) * 1099511627776 ≤ (14574881841 : Int) * 2070396563089805256931 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 939288960269971289971 rfl
  have hBridge5 : (rup q11EdgeS000G012082P04AtanRatio) = N3.frac (14574881841) 1099511627776 := root129_rup_cert (14574881841 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G012082P04AtanUp = N3.frac (14574881841) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14574881841 : Int) * 1099511627776 = (14574881841 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G012082P04AtanRatio) = q11EdgeS000G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G012082P04AtanH0 : Rat := ((1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393 : Rat) / (693 * 2 ^ 360))
def q11EdgeS000G012082P04AtanH1 : Rat := ((114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351 : Rat) / (693 * 2 ^ 288))
def q11EdgeS000G012082P04AtanH2 : Rat := ((72972259394440532926039838943583555320356193125988358277229894568573 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS000G012082P04AtanH3 : Rat := ((2207472086616304130804948098035943106510021359 : Rat) / (693 * 2 ^ 144))
def q11EdgeS000G012082P04AtanH4 : Rat := ((51938563168496372131631 : Rat) / (99 * 2 ^ 72))
def q11EdgeS000G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G012082P04AtanP1 : Rat := ((829793674413913225 : Rat) / (1 * 2 ^ 72))
def q11EdgeS000G012082P04AtanP2 : Rat := ((688557542097343427551201457829900625 : Rat) / (1 * 2 ^ 144))
def q11EdgeS000G012082P04AtanP3 : Rat := ((571360692902367341235048962837100954708721919123265625 : Rat) / (1 * 2 ^ 216))
def q11EdgeS000G012082P04AtanP4 : Rat := ((474111488779134866418496452787762063957467566927691467019156297375390625 : Rat) / (1 * 2 ^ 288))
def q11EdgeS000G012082P04AtanP5 : Rat := ((393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625 : Rat) / (1 * 2 ^ 360))
def q11EdgeS000G012082P04AtanP6 : Rat := ((326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS000G012082P04AtanH6_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 6 0 = q11EdgeS000G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G012082P04AtanH5_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 5 1 = q11EdgeS000G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-829793674413913225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH6)) = q11EdgeS000G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 5 0 q11EdgeS000G012082P04AtanH6 q11EdgeS000G012082P04AtanH5 q11EdgeS000G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8b368bb786f6cb03 : q11EdgeS000G012082P04AtanH4 = N3.frac (51938563168496372131631) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanH4_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 4 2 = q11EdgeS000G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH4 = N3.frac (51938563168496372131631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8b368bb786f6cb03
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-829793674413913225 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-829793674413913225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH5) = N3.frac (-829793674413913225) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-829793674413913225 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51938563168496372131631 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH5)) = N3.frac (51938563168496372131631) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51938563168496372131631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51938563168496372131631 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH5)) = q11EdgeS000G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 4 1 q11EdgeS000G012082P04AtanH5 q11EdgeS000G012082P04AtanH4 q11EdgeS000G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2392a4b6b3e5d447 : q11EdgeS000G012082P04AtanH3 = N3.frac (2207472086616304130804948098035943106510021359) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanH3_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 3 3 = q11EdgeS000G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH3 = N3.frac (2207472086616304130804948098035943106510021359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2392a4b6b3e5d447
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH4 = N3.frac (51938563168496372131631) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_8b368bb786f6cb03
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-829793674413913225 : Int) * (51938563168496372131631 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-43098291175365743869715850892097511719975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH4) = N3.frac (-43098291175365743869715850892097511719975) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-43098291175365743869715850892097511719975 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2207472086616304130804948098035943106510021359 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH4)) = N3.frac (2207472086616304130804948098035943106510021359) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2207472086616304130804948098035943106510021359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2207472086616304130804948098035943106510021359 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH4)) = q11EdgeS000G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 3 2 q11EdgeS000G012082P04AtanH4 q11EdgeS000G012082P04AtanH3 q11EdgeS000G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b691068cbc5b8f0 : q11EdgeS000G012082P04AtanH2 = N3.frac (72972259394440532926039838943583555320356193125988358277229894568573) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanH2_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 2 4 = q11EdgeS000G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH2 = N3.frac (72972259394440532926039838943583555320356193125988358277229894568573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0b691068cbc5b8f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH3 = N3.frac (2207472086616304130804948098035943106510021359) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2392a4b6b3e5d447
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-829793674413913225 : Int) * (2207472086616304130804948098035943106510021359 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-1831746373919491123470848240010855327621597318435164401522572775 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH3) = N3.frac (-1831746373919491123470848240010855327621597318435164401522572775) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-1831746373919491123470848240010855327621597318435164401522572775 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72972259394440532926039838943583555320356193125988358277229894568573 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH3)) = N3.frac (72972259394440532926039838943583555320356193125988358277229894568573) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72972259394440532926039838943583555320356193125988358277229894568573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72972259394440532926039838943583555320356193125988358277229894568573 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH3)) = q11EdgeS000G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 2 3 q11EdgeS000G012082P04AtanH3 q11EdgeS000G012082P04AtanH2 q11EdgeS000G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_078528717e2f6138 : q11EdgeS000G012082P04AtanH1 = N3.frac (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351) (((693 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanH1_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 1 5 = q11EdgeS000G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH1 = N3.frac (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_078528717e2f6138
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH2 = N3.frac (72972259394440532926039838943583555320356193125988358277229894568573) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_0b691068cbc5b8f0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-829793674413913225 : Int) * (72972259394440532926039838943583555320356193125988358277229894568573 : Int) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (-12110383850639601642541199256300062662175974984456392948318315488734500866898006815585 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH2) = N3.frac (-12110383850639601642541199256300062662175974984456392948318315488734500866898006815585) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 288 : Nat) : Int) + (-12110383850639601642541199256300062662175974984456392948318315488734500866898006815585 : Int) * 3) * (((693 * 2 ^ 288 : Nat) : Int) : Int) = (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351 : Int) * 3 * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH2)) = N3.frac (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351) (((693 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351 : Int) * ((693 * 2 ^ 288 : Nat) : Int) = (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351 : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH2)) = q11EdgeS000G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 1 4 q11EdgeS000G012082P04AtanH2 q11EdgeS000G012082P04AtanH1 q11EdgeS000G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cbda6861f9a0e87 : q11EdgeS000G012082P04AtanH0 = N3.frac (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393) (((693 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanH0_exact : hsum (-q11EdgeS000G012082P04AtanDown ^ 2) 0 6 = q11EdgeS000G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge8 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (-829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G012082P04AtanH0 = N3.frac (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6cbda6861f9a0e87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G012082P04AtanH1 = N3.frac (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351) (((693 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_078528717e2f6138
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-829793674413913225 : Int) * (114869557226810074736250758122659314000543194859202866335798860346831109309028311741320351 : Int) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (-95318031969534012101679112064459390518075237892168344704089533386504339688515687154274981796414846240541975 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH1) = N3.frac (-95318031969534012101679112064459390518075237892168344704089533386504339688515687154274981796414846240541975) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 360 : Nat) : Int) + (-95318031969534012101679112064459390518075237892168344704089533386504339688515687154274981796414846240541975 : Int) * 1) * (((693 * 2 ^ 360 : Nat) : Int) : Int) = (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393 : Int) * 1 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH1)) = N3.frac (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393) (((693 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) = (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393 : Int) * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G012082P04AtanDown ^ 2)) * q11EdgeS000G012082P04AtanH1)) = q11EdgeS000G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G012082P04AtanDown ^ 2) 0 5 q11EdgeS000G012082P04AtanH1 q11EdgeS000G012082P04AtanH0 q11EdgeS000G012082P04AtanH1_exact hBridge33
theorem q11EdgeS000G012082P04AtanP0_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_cf84b9747e7d69f6 : q11EdgeS000G012082P04AtanP1 = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP1_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP1 = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf84b9747e7d69f6
  have hBridge2 : q11EdgeS000G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP0 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (829793674413913225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (829793674413913225 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP0 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 0 q11EdgeS000G012082P04AtanP0 q11EdgeS000G012082P04AtanP1 q11EdgeS000G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_da16b42d0cf55723 : q11EdgeS000G012082P04AtanP2 = N3.frac (688557542097343427551201457829900625) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP2_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP2 = N3.frac (688557542097343427551201457829900625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_da16b42d0cf55723
  have hBridge2 : q11EdgeS000G012082P04AtanP1 = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_cf84b9747e7d69f6
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (829793674413913225 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (688557542097343427551201457829900625 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP1 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (688557542097343427551201457829900625) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (688557542097343427551201457829900625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (688557542097343427551201457829900625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP1 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 1 q11EdgeS000G012082P04AtanP1 q11EdgeS000G012082P04AtanP2 q11EdgeS000G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c72a8f2e19216683 : q11EdgeS000G012082P04AtanP3 = N3.frac (571360692902367341235048962837100954708721919123265625) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP3_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP3 = N3.frac (571360692902367341235048962837100954708721919123265625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c72a8f2e19216683
  have hBridge2 : q11EdgeS000G012082P04AtanP2 = N3.frac (688557542097343427551201457829900625) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_da16b42d0cf55723
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (688557542097343427551201457829900625 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (571360692902367341235048962837100954708721919123265625 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP2 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (571360692902367341235048962837100954708721919123265625) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (571360692902367341235048962837100954708721919123265625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (571360692902367341235048962837100954708721919123265625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP2 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 2 q11EdgeS000G012082P04AtanP2 q11EdgeS000G012082P04AtanP3 q11EdgeS000G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47d872932eec6e70 : q11EdgeS000G012082P04AtanP4 = N3.frac (474111488779134866418496452787762063957467566927691467019156297375390625) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP4_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP4 = N3.frac (474111488779134866418496452787762063957467566927691467019156297375390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47d872932eec6e70
  have hBridge2 : q11EdgeS000G012082P04AtanP3 = N3.frac (571360692902367341235048962837100954708721919123265625) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_c72a8f2e19216683
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (571360692902367341235048962837100954708721919123265625 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (474111488779134866418496452787762063957467566927691467019156297375390625 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP3 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (474111488779134866418496452787762063957467566927691467019156297375390625) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474111488779134866418496452787762063957467566927691467019156297375390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (474111488779134866418496452787762063957467566927691467019156297375390625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP3 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 3 q11EdgeS000G012082P04AtanP3 q11EdgeS000G012082P04AtanP4 q11EdgeS000G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_75ef33afafbdd05a : q11EdgeS000G012082P04AtanP5 = N3.frac (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP5_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP5 = N3.frac (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_75ef33afafbdd05a
  have hBridge2 : q11EdgeS000G012082P04AtanP4 = N3.frac (474111488779134866418496452787762063957467566927691467019156297375390625) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_47d872932eec6e70
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (474111488779134866418496452787762063957467566927691467019156297375390625 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP4 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP4 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 4 q11EdgeS000G012082P04AtanP4 q11EdgeS000G012082P04AtanP5 q11EdgeS000G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_64d7fbaa9a0c5825 : q11EdgeS000G012082P04AtanP6 = N3.frac (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanP6_exact : (q11EdgeS000G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS000G012082P04AtanP6 = N3.frac (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_64d7fbaa9a0c5825
  have hBridge2 : q11EdgeS000G012082P04AtanP5 = N3.frac (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_75ef33afafbdd05a
  have hBridge3 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (910930115 : Int) * (910930115 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (829793674413913225 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G012082P04AtanDown ^ 2) = (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanDown) := pow_two q11EdgeS000G012082P04AtanDown
  have hBridge10 : (q11EdgeS000G012082P04AtanDown ^ 2) = N3.frac (829793674413913225) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (393414714355889110677026418383948691713532828522061658216219649298242063729613219228515625 : Int) * (829793674413913225 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G012082P04AtanP5 * (q11EdgeS000G012082P04AtanDown ^ 2)) = N3.frac (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G012082P04AtanP5 * (q11EdgeS000G012082P04AtanDown ^ 2)) = q11EdgeS000G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G012082P04AtanDown ^ 2) 5 q11EdgeS000G012082P04AtanP5 q11EdgeS000G012082P04AtanP6 q11EdgeS000G012082P04AtanP5_exact hBridge19
def q11EdgeS000G012082P04AtanSeries : QI := ⟨((91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Rat) / (9009 * 2 ^ 468)), ((91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G012082P04AtanShifted : QI := ⟨((91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Rat) / (9009 * 2 ^ 468)), ((91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Rat) / (9009 * 2 ^ 468))⟩
def q11EdgeS000G012082P04AtanPositive : QI := ⟨((1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Rat) / (859165191650390625 * 2 ^ 468)), ((1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS000G012082P04AtanValue : QI := ⟨((856267398963 : Rat) / 549755813888), ((214066849741 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_0e36920706c748a8 : q11EdgeS000G012082P04AtanSeries.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a6fa089f634f2a8 : q11EdgeS000G012082P04AtanSeries.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanSeries_exact : atser q11EdgeS000G012082P04AtanRatio = q11EdgeS000G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G012082P04AtanRatio q11EdgeS000G012082P04AtanDown q11EdgeS000G012082P04AtanUp q11EdgeS000G012082P04AtanH0 q11EdgeS000G012082P04AtanP6 q11EdgeS000G012082P04AtanSeries
    q11EdgeS000G012082P04AtanDown_exact q11EdgeS000G012082P04AtanUp_exact q11EdgeS000G012082P04AtanH0_exact q11EdgeS000G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04AtanDown = N3.frac (910930115) (68719476736) := rfl
  have hBridge5 : q11EdgeS000G012082P04AtanUp = N3.frac (14574881841) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G012082P04AtanH0 = N3.frac (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393) (((693 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6cbda6861f9a0e87
  have hBridge7 : q11EdgeS000G012082P04AtanP6 = N3.frac (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_64d7fbaa9a0c5825
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (910930115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 910930115 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G012082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (910930115 : Int) * (1627444691830296892915308374462946100580829931155573502055448553738434350064735135633189130898848296354890396393 : Int) * (((693 * 2 ^ 396 : Nat) : Int) : Int) = (1482488380285111909147484542809994554640896975982988653118322487433535682424419434546881572826437931966114389598671075195 : Int) * 68719476736 * ((693 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) = N3.frac (1482488380285111909147484542809994554640896975982988653118322487433535682424419434546881572826437931966114389598671075195) (((693 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (910930115 : Int) * (326453041393873321866782238648587865767965252520612682622707713783303026152942255211577161608663164306640625 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) = N3.frac (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat)) = N3.frac (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((1482488380285111909147484542809994554640896975982988653118322487433535682424419434546881572826437931966114389598671075195 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) - ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat))) = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((1482488380285111909147484542809994554640896975982988653118322487433535682424419434546881572826437931966114389598671075195 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (297375906539020785383539959332115589151617150794605750851961639328011310693347696128241333155553121258112039794921875 : Int) * ((693 * 2 ^ 396 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (91011094697927573099476118451322295995474342800894366775701066211808185177045645648397408071473830938069369889907349273535156642765986059178735 : Int) * ((693 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) + ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat))) = N3.frac (91011094697927573099476118451322295995474342800894366775701066211808185177045645648397408071473830938069369889907349273535156642765986059178735) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14574881841 : Int) * 68719476736 - (910930115 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS000G012082P04AtanUp - q11EdgeS000G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((91011094697927573099476118451322295995474342800894366775701066211808185177045645648397408071473830938069369889907349273535156642765986059178735 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 468 : Nat) : Int)) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) + ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P04AtanUp - q11EdgeS000G012082P04AtanDown)) = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G012082P04AtanSeries.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e36920706c748a8
  have hBridge52 : q11EdgeS000G012082P04AtanSeries.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a6fa089f634f2a8
  have hInt53 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) - ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat))) = q11EdgeS000G012082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanH0) + ((q11EdgeS000G012082P04AtanDown * q11EdgeS000G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS000G012082P04AtanUp - q11EdgeS000G012082P04AtanDown)) = q11EdgeS000G012082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7b9653d9abc0656a : q11EdgeS000G012082P04AtanShifted.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6529fe5104e1d1b : q11EdgeS000G012082P04AtanShifted.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanShifted_exact : atanS q11EdgeS000G012082P04AtanReduced = q11EdgeS000G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G012082P04AtanReduced q11EdgeS000G012082P04AtanRatio q11EdgeS000G012082P04AtanIndex q11EdgeS000G012082P04AtanSeries q11EdgeS000G012082P04AtanShifted
    q11EdgeS000G012082P04AtanIndex_exact q11EdgeS000G012082P04AtanRatio_exact q11EdgeS000G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04AtanSeries.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0e36920706c748a8
  have hBridge5 : q11EdgeS000G012082P04AtanSeries.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a6fa089f634f2a8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G012082P04AtanSeries.lo) = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) + (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * 1) * (((9009 * 2 ^ 468 : Nat) : Int) : Int) = (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * 1 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G012082P04AtanSeries.hi) = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G012082P04AtanShifted.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b9653d9abc0656a
  have hBridge17 : q11EdgeS000G012082P04AtanShifted.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6529fe5104e1d1b
  have hInt18 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G012082P04AtanSeries.lo) = q11EdgeS000G012082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) = (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G012082P04AtanSeries.hi) = q11EdgeS000G012082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G012082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_06d5727235f08e94 : q11EdgeS000G012082P04AtanPositive.lo = N3.frac (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a56d8ce0dafffa3 : q11EdgeS000G012082P04AtanPositive.hi = N3.frac (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G012082P04AtanPositive_exact : atanP q11EdgeS000G012082P04AtanMagnitude = q11EdgeS000G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G012082P04AtanMagnitude q11EdgeS000G012082P04AtanReduced q11EdgeS000G012082P04AtanShifted q11EdgeS000G012082P04AtanPositive
    q11EdgeS000G012082P04AtanReduced_exact q11EdgeS000G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04AtanMagnitude = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (1 : Int) * 27444716825000000000 < (2070396563089805256931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2042951846264805256930 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G012082P04AtanShifted.lo = N3.frac (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7b9653d9abc0656a
  have hBridge24 : q11EdgeS000G012082P04AtanShifted.hi = N3.frac (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839) (((9009 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c6529fe5104e1d1b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (91011094704172318418059723718807779341710603071959082178716249093235897812484926488902628380965613294217418254677198628422977837417793106137839 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Int) * 100000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P04AtanShifted.hi) = N3.frac (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 468 : Nat) : Int) - (91011094697927573099475706288315832912665801214510732463494502070437183853474964829565299447797209958162536147419595676909092899478830297459985 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Int) * 200000000000000000000 * ((9009 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P04AtanShifted.lo) = N3.frac (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G012082P04AtanPositive.lo = N3.frac (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06d5727235f08e94
  have hBridge46 : q11EdgeS000G012082P04AtanPositive.hi = N3.frac (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1a56d8ce0dafffa3
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G012082P04AtanShifted.hi) = q11EdgeS000G012082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G012082P04AtanShifted.lo) = q11EdgeS000G012082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G012082P04AtanValue_exact : atanI q11EdgeS000G012082P04AtanArgument = q11EdgeS000G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G012082P04AtanArgument q11EdgeS000G012082P04AtanMagnitude q11EdgeS000G012082P04AtanPositive q11EdgeS000G012082P04AtanValue
    q11EdgeS000G012082P04AtanMagnitude_exact q11EdgeS000G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04AtanArgument = N3.frac (2070396563089805256931) (27444716825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27444716825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27444716824999999999 rfl
  have hInt7 : (0 : Int) * 27444716825000000000 ≤ (2070396563089805256931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070396563089805256931 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G012082P04AtanPositive.lo = N3.frac (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_06d5727235f08e94
  have hBridge10 : q11EdgeS000G012082P04AtanPositive.hi = N3.frac (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1a56d8ce0dafffa3
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712534797926 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 54604770608540165160997134768852063470632729002973125434688331878803230737879539149758723430043977897533503936616201812162208218972885906507819506099596296192 rfl
  have hInt13 : (1019892088151972741218817481691687953959131944325319268322256370500911081765673285147819870912202188439324035733120382067317903575017145375244426576879875774017 : Int) * 1099511627776 < ((1712534797926 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 600204236109372082534888683757451221528562772840231715072906188563034703923480649974806794157985618316157451778468997888159114388246057683892180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS000G012082P04AtanPositive.lo) = N3.frac (1712534797926) 1099511627776 := root129_rdn_cert (1712534797926 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712534797928 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54604774208433967878650711722908602449462614065211590955309052820786818072565923731282739865694011093689268997090088656781762224104509957030464283618725330943 rfl
  have hInt17 : (1019892088152568286544374700995000639361147903136106488264710476655337249435066303226879315496280207049289255489797712947052157011766987229981332681798294710719 : Int) * 1099511627776 ≤ (1712534797928 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 600204232509478279817235106803394682549732887777993249552285467621051116588794265393282777722335585120001686717995111043539560383114433633369535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS000G012082P04AtanPositive.hi) = N3.frac (1712534797928) 1099511627776 := root129_rup_cert (1712534797928 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G012082P04AtanValue.lo = N3.frac (856267398963) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G012082P04AtanValue.hi = N3.frac (214066849741) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712534797926 : Int) * 549755813888 = (856267398963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G012082P04AtanPositive.lo) = q11EdgeS000G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712534797928 : Int) * 137438953472 = (214066849741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G012082P04AtanPositive.hi) = q11EdgeS000G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G012082P04 : EV := ⟨⟨((-216131718709 : Rat) / 274877906944), ((-844264525 : Rat) / 1073741824)⟩, ⟨((277402684989 : Rat) / 549755813888), ((1109610741447 : Rat) / 2199023255552)⟩, ⟨((856267398963 : Rat) / 549755813888), ((214066849741 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G012082P04AtU_exact : edge q11EdgeS000G012082P04U q11EdgeS000G012082Y = q11EdgeS000G012082P04 := by
  refine q11Edge082_exact q11EdgeS000G012082P04U q11EdgeS000G012082Y q11EdgeS000G012082P04LogArgument q11EdgeS000G012082P04AtanArgument q11EdgeS000G012082P04LogValue q11EdgeS000G012082P04AtanValue q11EdgeS000G012082P04
    q11EdgeS000G012082P04LogArgument_exact q11EdgeS000G012082P04AtanArgument_exact q11EdgeS000G012082P04LogValue_exact q11EdgeS000G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G012082P04U = N3.frac (2070396563089805256931) (1250114904365912845000) := rfl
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
  have hInt17 : 0 < (1250114904365912845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250114904365912844999 rfl
  have hInt18 : (0 : Int) * 1250114904365912845000 ≤ (2070396563089805256931 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2070396563089805256931 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250022980873182569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250022980873182568 rfl
  have hInt22 : (0 : Int) * 250022980873182569 ≤ (5488943365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5488943365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G012082P04LogValue.lo = N3.frac (277402684989) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G012082P04LogValue.hi = N3.frac (1109610741447) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (277402684989 : Int) * (549755813888 : Int) = (277402684989 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) = N3.frac (277402684989) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1109610741447 : Int) * (2199023255552 : Int) = (1109610741447 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) = N3.frac (1109610741447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G012082P04AtanValue.lo = N3.frac (856267398963) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G012082P04AtanValue.hi = N3.frac (214066849741) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((277402684989 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-272353128899 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-272353128899) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2070396563089805256931 : Int) * (-272353128899 : Int) * (687257936703201700667048591360000 : Int) = (-563878982019244316853736456148969 : Int) * 1250114904365912845000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-563878982019244316853736456148969) (687257936703201700667048591360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5488943365000000 : Int) * (856267398963 : Int) * (2147681052197505314584526848 : Int) = (73437550909433855163984375 : Int) * 250022980873182569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.lo) = N3.frac (73437550909433855163984375) (2147681052197505314584526848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147681052197505314584526848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687257936703201700667048591360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-563878982019244316853736456148969 : Int) * 2147681052197505314584526848 + (73437550909433855163984375 : Int) * 687257936703201700667048591360000) * (687257936703201700667048591360000 : Int) = (-540378965728225483201261456148969 : Int) * 687257936703201700667048591360000 * 2147681052197505314584526848 := rfl
  have hBridge57 : ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.lo)) = N3.frac (-540378965728225483201261456148969) (687257936703201700667048591360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1109610741447 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1089412514105 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1089412514105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250114904365912845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2070396563089805256931 : Int) * (-1089412514105 : Int) * (549806349362561360533638873088000 : Int) = (-451103184998003198369609237302351 : Int) * 1250114904365912845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-451103184998003198369609237302351) (549806349362561360533638873088000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250022980873182569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5488943365000000 : Int) * (214066849741 : Int) * (536920263049376328646131712 : Int) = (18359387727379904976015625 : Int) * 250022980873182569 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.hi) = N3.frac (18359387727379904976015625) (536920263049376328646131712) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549806349362561360533638873088000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536920263049376328646131712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42292796104812412348741451776000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-451103184998003198369609237302351 : Int) * 536920263049376328646131712 + (18359387727379904976015625 : Int) * 549806349362561360533638873088000) * (42292796104812412348741451776000 : Int) = (-33254090151166628898013018254027 : Int) * 549806349362561360533638873088000 * 536920263049376328646131712 := rfl
  have hBridge77 : ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.hi)) = N3.frac (-33254090151166628898013018254027) (42292796104812412348741451776000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687257936703201700667048591360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-864526874836 : Int) * 687257936703201700667048591360000 ≤ (-540378965728225483201261456148969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503948890460728185295881482797056 rfl
  have hInt80 : (-540378965728225483201261456148969 : Int) * 1099511627776 < ((-864526874836 : Int)+1) * 687257936703201700667048591360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183309046242473515371167108562943 rfl
  have hBridge81 : (rdn ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.lo))) = N3.frac (-864526874836) 1099511627776 := root129_rdn_cert (-864526874836 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42292796104812412348741451776000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-864526873600 : Int)-1) * 42292796104812412348741451776000 < (-33254090151166628898013018254027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18955513371477818455160728322047 rfl
  have hInt84 : (-33254090151166628898013018254027 : Int) * 1099511627776 ≤ (-864526873600 : Int) * 42292796104812412348741451776000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23337282733334593893580723453952 rfl
  have hBridge85 : (rup ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.hi))) = N3.frac (-864526873600) 1099511627776 := root129_rup_cert (-864526873600 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G012082P04.g.lo = N3.frac (-216131718709) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-864526874836 : Int) * 274877906944 = (-216131718709 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.lo))) = q11EdgeS000G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G012082P04.g.hi = N3.frac (-844264525) (1073741824) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-864526873600 : Int) * 1073741824 = (-844264525 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS000G012082Y * q11EdgeS000G012082P04AtanValue.hi))) = q11EdgeS000G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G012082P04.l.lo = N3.frac (277402684989) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (277402684989 : Int) * 549755813888 = (277402684989 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.lo) = q11EdgeS000G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G012082P04.l.hi = N3.frac (1109610741447) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1109610741447 : Int) * 2199023255552 = (1109610741447 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G012082P04LogValue.hi) = q11EdgeS000G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G012082P04.a.lo = N3.frac (856267398963) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856267398963 : Int) * 549755813888 = (856267398963 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G012082P04AtanValue.lo = q11EdgeS000G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G012082P04.a.hi = N3.frac (214066849741) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (214066849741 : Int) * 137438953472 = (214066849741 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G012082P04AtanValue.hi = q11EdgeS000G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G012082P04_exact : edge (q11EdgeS000G012082X - pinnedEdge 4) q11EdgeS000G012082Y = q11EdgeS000G012082P04 := by
  rw [q11EdgeS000G012082P04U_exact]
  exact q11EdgeS000G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
