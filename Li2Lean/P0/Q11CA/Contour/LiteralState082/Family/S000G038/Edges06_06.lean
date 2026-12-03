/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082P06U : Rat := ((439186399168186108209 : Rat) / 312772648958280205000)
def q11EdgeS000G038082P06LogArgument : Rat := ((193331505214978935680712915776489457187681 : Rat) / 97826729936379579405966631294842025000000)
def q11EdgeS000G038082P06AtanArgument : Rat := ((439186399168186108209 : Rat) / 21137928012500000000)
theorem q11EdgeS000G038082P06U_exact : q11EdgeS000G038082X - pinnedEdge 6 = q11EdgeS000G038082P06U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (32 : Int) * 312772648958280205000) * (312772648958280205000 : Int) = (439186399168186108209 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 6) = N3.frac (439186399168186108209) (312772648958280205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P06U = N3.frac (439186399168186108209) (312772648958280205000) := rfl
  have hInt9 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (439186399168186108209 : Int) * 312772648958280205000 = (439186399168186108209 : Int) * 312772648958280205000 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 6) = q11EdgeS000G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P06LogArgument_exact : q11EdgeS000G038082P06U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P06LogArgument := by
  have hBridge1 : q11EdgeS000G038082P06U = N3.frac (439186399168186108209) (312772648958280205000) := rfl
  have hInt2 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (439186399168186108209 : Int) * (439186399168186108209 : Int) * (97826729936379579405966631294842025000000 : Int) = (192884693214317303480556665776489457187681 : Int) * 312772648958280205000 * 312772648958280205000 := rfl
  have hBridge6 : (q11EdgeS000G038082P06U * q11EdgeS000G038082P06U) = N3.frac (192884693214317303480556665776489457187681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06U ^ 2) = (q11EdgeS000G038082P06U * q11EdgeS000G038082P06U) := pow_two q11EdgeS000G038082P06U
  have hBridge8 : (q11EdgeS000G038082P06U ^ 2) = N3.frac (192884693214317303480556665776489457187681) (97826729936379579405966631294842025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((192884693214317303480556665776489457187681 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 97826729936379579405966631294842025000000) * (97826729936379579405966631294842025000000 : Int) = (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P06U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P06LogArgument = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := rfl
  have hInt23 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 = (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P06U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P06AtanArgument_exact : q11EdgeS000G038082P06U / q11EdgeS000G038082Y = q11EdgeS000G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P06U = N3.frac (439186399168186108209) (312772648958280205000) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (439186399168186108209 : Int) * 62554529791656041 * (21137928012500000000 : Int) = (439186399168186108209 : Int) * 312772648958280205000 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P06U / q11EdgeS000G038082Y) = N3.frac (439186399168186108209) (21137928012500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P06AtanArgument = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hInt10 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (439186399168186108209 : Int) * 21137928012500000000 = (439186399168186108209 : Int) * 21137928012500000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P06U / q11EdgeS000G038082Y) = q11EdgeS000G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P06LogK : Int := 1
def q11EdgeS000G038082P06LogDown : Rat := ((1086462964353 : Rat) / 1099511627776)
def q11EdgeS000G038082P06LogUp : Rat := ((543231482177 : Rat) / 549755813888)
def q11EdgeS000G038082P06LogY : Rat := ((-13048663423 : Rat) / 2185974592129)
theorem q11EdgeS000G038082P06LogK_exact : logRed q11EdgeS000G038082P06LogArgument = q11EdgeS000G038082P06LogK := by
  have hBridge1 : q11EdgeS000G038082P06LogArgument = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := rfl
  have hInt2 : (97826729936379579405966631294842025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (43582564681280674309449933728814827722721 : Int) * 193331505214978935680712915776489457187681 + (-86130680606832525091407822340602660397933 : Int) * 97826729936379579405966631294842025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P06LogArgument.num = (193331505214978935680712915776489457187681 : Int) ∧ q11EdgeS000G038082P06LogArgument.den = (97826729936379579405966631294842025000000 : Nat) := N3.canonical hInt2 (43582564681280674309449933728814827722721) (-86130680606832525091407822340602660397933) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193331505214978935680712915776489457187681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193331505214978935680712915776489457187681 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193331505214978935680712915776489457187681 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97826729936379579405966631294842025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97826729936379579405966631294842025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97826729936379579405966631294842025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193331505214978935680712915776489457187681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P06LogArgument / pow2z (1 : Int)) = N3.frac (193331505214978935680712915776489457187681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195653459872759158811933262589684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195653459872759158811933262589684049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193331505214978935680712915776489457187681 : Int) * 3 ≤ (4 : Int) * 195653459872759158811933262589684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 202619323846099828205594303029267828436957 rfl
  have hBridge42 : (q11EdgeS000G038082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195653459872759158811933262589684050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195653459872759158811933262589684049999999 rfl
  have hInt45 : (2 : Int) * 195653459872759158811933262589684050000000 ≤ (193331505214978935680712915776489457187681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188687595899418489418272222150100271563043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193331505214978935680712915776489457187681 : Int) - (Nat.log2 97826729936379579405966631294842025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G038082P06LogDown_exact : rdn (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK) = q11EdgeS000G038082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogArgument = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193331505214978935680712915776489457187681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK) = N3.frac (193331505214978935680712915776489457187681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195653459872759158811933262589684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086462964353 : Int) * 195653459872759158811933262589684050000000 ≤ (193331505214978935680712915776489457187681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27072511808950529564223582647129794627456 rfl
  have hInt18 : (193331505214978935680712915776489457187681 : Int) * 1099511627776 < ((1086462964353 : Int)+1) * 195653459872759158811933262589684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168580948063808629247709679942554255372543 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK)) = N3.frac (1086462964353) 1099511627776 := root129_rdn_cert (1086462964353 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P06LogDown = N3.frac (1086462964353) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086462964353 : Int) * 1099511627776 = (1086462964353 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK)) = q11EdgeS000G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P06LogUp_exact : rup (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK) = q11EdgeS000G038082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogArgument = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := rfl
  have hInt10 : (97826729936379579405966631294842025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195653459872759158811933262589684050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193331505214978935680712915776489457187681 : Int) * 1 * (195653459872759158811933262589684050000000 : Int) = (193331505214978935680712915776489457187681 : Int) * 97826729936379579405966631294842025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK) = N3.frac (193331505214978935680712915776489457187681) (195653459872759158811933262589684050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195653459872759158811933262589684050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086462964354 : Int)-1) * 195653459872759158811933262589684050000000 < (193331505214978935680712915776489457187681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27072511808950529564223582647129794627455 rfl
  have hInt18 : (193331505214978935680712915776489457187681 : Int) * 1099511627776 ≤ (1086462964354 : Int) * 195653459872759158811933262589684050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 168580948063808629247709679942554255372544 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK)) = N3.frac (1086462964354) 1099511627776 := root129_rup_cert (1086462964354 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P06LogUp = N3.frac (543231482177) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086462964354 : Int) * 549755813888 = (543231482177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P06LogArgument / pow2z q11EdgeS000G038082P06LogK)) = q11EdgeS000G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P06LogY_exact : logCoordinate q11EdgeS000G038082P06LogDown = q11EdgeS000G038082P06LogY := by
  have hBridge1 : q11EdgeS000G038082P06LogDown = N3.frac (1086462964353) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086462964353 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13048663423 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P06LogDown - (1 : Rat)) = N3.frac (-13048663423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086462964353 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185974592129 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P06LogDown + (1 : Rat)) = N3.frac (2185974592129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13048663423 : Int) * 1099511627776 * (2185974592129 : Int) = (-13048663423 : Int) * 1099511627776 * (2185974592129 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P06LogDown - (1 : Rat)) / (q11EdgeS000G038082P06LogDown + (1 : Rat))) = N3.frac (-13048663423) (2185974592129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P06LogDown = ((q11EdgeS000G038082P06LogDown - (1 : Rat)) / (q11EdgeS000G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P06LogDown = N3.frac (-13048663423) (2185974592129) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt23 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13048663423 : Int) * 2185974592129 = (-13048663423 : Int) * 2185974592129 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P06LogDown = q11EdgeS000G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P06LogH0 : Rat := ((8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908 : Rat) / 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465)
def q11EdgeS000G038082P06LogH1 : Rat := ((602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867 : Rat) / 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865)
def q11EdgeS000G038082P06LogH2 : Rat := ((75616217112704474334047174173574562765428771030252067544280444768809761548128 : Rat) / 378071462801694539835575658875938267283415206003876828928542272407495545648265)
def q11EdgeS000G038082P06LogH3 : Rat := ((2260620543169795382177389519266454529217823337289455 : Rat) / 15823905247554951514088401707052659952345251461092533)
def q11EdgeS000G038082P06LogH4 : Rat := ((52564866500323167638971412 : Rat) / 473070006825921242966511459)
def q11EdgeS000G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P06LogP1 : Rat := ((170267617126738076929 : Rat) / 4778484917433547908752641)
def q11EdgeS000G038082P06LogP2 : Rat := ((28991061442017469699789556529661122071041 : Rat) / 22833918106139901174730738394015382326616524474881)
def q11EdgeS000G038082P06LogP3 : Rat := ((4936238949707169613444648939566044423149241338637054061113089 : Rat) / 109111533276102320298867434019029802967796596249315102143879443696246910721)
def q11EdgeS000G038082P06LogP4 : Rat := ((840481643534832049643944960833086508031880568064941200110067929146195541050823681 : Rat) / 521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161)
def q11EdgeS000G038082P06LogP5 : Rat := ((143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649 : Rat) / 2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201)
def q11EdgeS000G038082P06LogP6 : Rat := ((24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921 : Rat) / 11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841)
theorem q11EdgeS000G038082P06LogH6_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 6 0 = q11EdgeS000G038082P06LogH6 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P06LogH5_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 5 1 = q11EdgeS000G038082P06LogH5 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4778484917433547908752641 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH6)) = q11EdgeS000G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 5 0 q11EdgeS000G038082P06LogH6 q11EdgeS000G038082P06LogH5 q11EdgeS000G038082P06LogH6_exact hBridge32
theorem q11EdgeS000G038082P06LogH4_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 4 2 = q11EdgeS000G038082P06LogH4 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH4 = N3.frac (52564866500323167638971412) (473070006825921242966511459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52563334091769026996279051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (1 : Int) * (52563334091769026996279051 : Int) = (170267617126738076929 : Int) * 4778484917433547908752641 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH5) = N3.frac (170267617126738076929) (52563334091769026996279051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52563334091769026996279051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473070006825921242966511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52563334091769026996279051 + (170267617126738076929 : Int) * 9) * (473070006825921242966511459 : Int) = (52564866500323167638971412 : Int) * 9 * 52563334091769026996279051 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH5)) = N3.frac (52564866500323167638971412) (473070006825921242966511459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473070006825921242966511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473070006825921242966511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52564866500323167638971412 : Int) * 473070006825921242966511459 = (52564866500323167638971412 : Int) * 473070006825921242966511459 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH5)) = q11EdgeS000G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 4 1 q11EdgeS000G038082P06LogH5 q11EdgeS000G038082P06LogH4 q11EdgeS000G038082P06LogH5_exact hBridge32
theorem q11EdgeS000G038082P06LogH3_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 3 3 = q11EdgeS000G038082P06LogH3 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH3 = N3.frac (2260620543169795382177389519266454529217823337289455) (15823905247554951514088401707052659952345251461092533) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH4 = N3.frac (52564866500323167638971412) (473070006825921242966511459) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473070006825921242966511459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2260557892507850216298343101007522850335035923013219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (52564866500323167638971412 : Int) * (2260557892507850216298343101007522850335035923013219 : Int) = (8950094563595125578059751275954126112487753748 : Int) * 4778484917433547908752641 * 473070006825921242966511459 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH4) = N3.frac (8950094563595125578059751275954126112487753748) (2260557892507850216298343101007522850335035923013219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2260557892507850216298343101007522850335035923013219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15823905247554951514088401707052659952345251461092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2260557892507850216298343101007522850335035923013219 + (8950094563595125578059751275954126112487753748 : Int) * 7) * (15823905247554951514088401707052659952345251461092533 : Int) = (2260620543169795382177389519266454529217823337289455 : Int) * 7 * 2260557892507850216298343101007522850335035923013219 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH4)) = N3.frac (2260620543169795382177389519266454529217823337289455) (15823905247554951514088401707052659952345251461092533) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15823905247554951514088401707052659952345251461092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15823905247554951514088401707052659952345251461092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2260620543169795382177389519266454529217823337289455 : Int) * 15823905247554951514088401707052659952345251461092533 = (2260620543169795382177389519266454529217823337289455 : Int) * 15823905247554951514088401707052659952345251461092533 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH4)) = q11EdgeS000G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 3 2 q11EdgeS000G038082P06LogH4 q11EdgeS000G038082P06LogH3 q11EdgeS000G038082P06LogH4_exact hBridge32
theorem q11EdgeS000G038082P06LogH2_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 2 4 = q11EdgeS000G038082P06LogH2 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH2 = N3.frac (75616217112704474334047174173574562765428771030252067544280444768809761548128) (378071462801694539835575658875938267283415206003876828928542272407495545648265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH3 = N3.frac (2260620543169795382177389519266454529217823337289455) (15823905247554951514088401707052659952345251461092533) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15823905247554951514088401707052659952345251461092533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75614292560338907967115131775187653456683041200775365785708454481499109129653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (2260620543169795382177389519266454529217823337289455 : Int) * (75614292560338907967115131775187653456683041200775365785708454481499109129653 : Int) = (384910473113273386408479677381861749145965895340351714398057462130483695 : Int) * 4778484917433547908752641 * 15823905247554951514088401707052659952345251461092533 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH3) = N3.frac (384910473113273386408479677381861749145965895340351714398057462130483695) (75614292560338907967115131775187653456683041200775365785708454481499109129653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75614292560338907967115131775187653456683041200775365785708454481499109129653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (378071462801694539835575658875938267283415206003876828928542272407495545648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 75614292560338907967115131775187653456683041200775365785708454481499109129653 + (384910473113273386408479677381861749145965895340351714398057462130483695 : Int) * 5) * (378071462801694539835575658875938267283415206003876828928542272407495545648265 : Int) = (75616217112704474334047174173574562765428771030252067544280444768809761548128 : Int) * 5 * 75614292560338907967115131775187653456683041200775365785708454481499109129653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH3)) = N3.frac (75616217112704474334047174173574562765428771030252067544280444768809761548128) (378071462801694539835575658875938267283415206003876828928542272407495545648265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (378071462801694539835575658875938267283415206003876828928542272407495545648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (378071462801694539835575658875938267283415206003876828928542272407495545648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (75616217112704474334047174173574562765428771030252067544280444768809761548128 : Int) * 378071462801694539835575658875938267283415206003876828928542272407495545648265 = (75616217112704474334047174173574562765428771030252067544280444768809761548128 : Int) * 378071462801694539835575658875938267283415206003876828928542272407495545648265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH3)) = q11EdgeS000G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 2 3 q11EdgeS000G038082P06LogH3 q11EdgeS000G038082P06LogH2 q11EdgeS000G038082P06LogH3_exact hBridge32
theorem q11EdgeS000G038082P06LogH1_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 1 5 = q11EdgeS000G038082P06LogH1 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH1 = N3.frac (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867) (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH2 = N3.frac (75616217112704474334047174173574562765428771030252067544280444768809761548128) (378071462801694539835575658875938267283415206003876828928542272407495545648265) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (378071462801694539835575658875938267283415206003876828928542272407495545648265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (75616217112704474334047174173574562765428771030252067544280444768809761548128 : Int) * (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) = (12874993103918265211605780243509461978212041761242105014589686433173673148197732549828792599938912 : Int) * 4778484917433547908752641 * 378071462801694539835575658875938267283415206003876828928542272407495545648265 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH2) = N3.frac (12874993103918265211605780243509461978212041761242105014589686433173673148197732549828792599938912) (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 + (12874993103918265211605780243509461978212041761242105014589686433173673148197732549828792599938912 : Int) * 3) * (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) = (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867 : Int) * 3 * 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH2)) = N3.frac (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867) (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867 : Int) * 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 = (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867 : Int) * 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH2)) = q11EdgeS000G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 1 4 q11EdgeS000G038082P06LogH2 q11EdgeS000G038082P06LogH1 q11EdgeS000G038082P06LogH2_exact hBridge32
theorem q11EdgeS000G038082P06LogH0_exact : hsum (q11EdgeS000G038082P06LogY ^ 2) 0 6 = q11EdgeS000G038082P06LogH0 := by
  have hBridge1 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt2 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge6 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge8 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P06LogH0 = N3.frac (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908) (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P06LogH1 = N3.frac (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867) (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865) := rfl
  have hInt19 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (170267617126738076929 : Int) * (602215802563082589165971777909001794620206976351057185320233010563009835912602228232942711976558544867 : Int) * (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) = (102537849698482237344579468674916411556380034118244712481886225856893413901339811855788324588129492458026638443026144073443 : Int) * 4778484917433547908752641 * 1806608782709936012702280516386274855474686292927887829645655262629729986718362091501178649551875817865 := rfl
  have hBridge23 : ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH1) = N3.frac (102537849698482237344579468674916411556380034118244712481886225856893413901339811855788324588129492458026638443026144073443) (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 + (102537849698482237344579468674916411556380034118244712481886225856893413901339811855788324588129492458026638443026144073443 : Int) * 1) * (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) = (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908 : Int) * 1 * 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH1)) = N3.frac (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908) (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908 : Int) * 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 = (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908 : Int) * 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P06LogY ^ 2) * q11EdgeS000G038082P06LogH1)) = q11EdgeS000G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 0 5 q11EdgeS000G038082P06LogH1 q11EdgeS000G038082P06LogH0 q11EdgeS000G038082P06LogH1_exact hBridge32
theorem q11EdgeS000G038082P06LogP0_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P06LogP0 := by
  have hBridge1 : q11EdgeS000G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P06LogP1_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P06LogP1 := by
  have hBridge1 : q11EdgeS000G038082P06LogP1 = N3.frac (170267617126738076929) (4778484917433547908752641) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (170267617126738076929 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 1 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP0 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170267617126738076929 : Int) * 4778484917433547908752641 = (170267617126738076929 : Int) * 4778484917433547908752641 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP0 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 0 q11EdgeS000G038082P06LogP0 q11EdgeS000G038082P06LogP1 q11EdgeS000G038082P06LogP0_exact hBridge19
theorem q11EdgeS000G038082P06LogP2_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P06LogP2 := by
  have hBridge1 : q11EdgeS000G038082P06LogP2 = N3.frac (28991061442017469699789556529661122071041) (22833918106139901174730738394015382326616524474881) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP1 = N3.frac (170267617126738076929) (4778484917433547908752641) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22833918106139901174730738394015382326616524474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170267617126738076929 : Int) * (170267617126738076929 : Int) * (22833918106139901174730738394015382326616524474881 : Int) = (28991061442017469699789556529661122071041 : Int) * 4778484917433547908752641 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP1 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (28991061442017469699789556529661122071041) (22833918106139901174730738394015382326616524474881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22833918106139901174730738394015382326616524474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22833918106139901174730738394015382326616524474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28991061442017469699789556529661122071041 : Int) * 22833918106139901174730738394015382326616524474881 = (28991061442017469699789556529661122071041 : Int) * 22833918106139901174730738394015382326616524474881 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP1 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 1 q11EdgeS000G038082P06LogP1 q11EdgeS000G038082P06LogP2 q11EdgeS000G038082P06LogP1_exact hBridge19
theorem q11EdgeS000G038082P06LogP3_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P06LogP3 := by
  have hBridge1 : q11EdgeS000G038082P06LogP3 = N3.frac (4936238949707169613444648939566044423149241338637054061113089) (109111533276102320298867434019029802967796596249315102143879443696246910721) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP2 = N3.frac (28991061442017469699789556529661122071041) (22833918106139901174730738394015382326616524474881) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (22833918106139901174730738394015382326616524474881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109111533276102320298867434019029802967796596249315102143879443696246910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28991061442017469699789556529661122071041 : Int) * (170267617126738076929 : Int) * (109111533276102320298867434019029802967796596249315102143879443696246910721 : Int) = (4936238949707169613444648939566044423149241338637054061113089 : Int) * 22833918106139901174730738394015382326616524474881 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP2 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (4936238949707169613444648939566044423149241338637054061113089) (109111533276102320298867434019029802967796596249315102143879443696246910721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109111533276102320298867434019029802967796596249315102143879443696246910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109111533276102320298867434019029802967796596249315102143879443696246910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4936238949707169613444648939566044423149241338637054061113089 : Int) * 109111533276102320298867434019029802967796596249315102143879443696246910721 = (4936238949707169613444648939566044423149241338637054061113089 : Int) * 109111533276102320298867434019029802967796596249315102143879443696246910721 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP2 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 2 q11EdgeS000G038082P06LogP2 q11EdgeS000G038082P06LogP3 q11EdgeS000G038082P06LogP2_exact hBridge19
theorem q11EdgeS000G038082P06LogP4_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P06LogP4 := by
  have hBridge1 : q11EdgeS000G038082P06LogP4 = N3.frac (840481643534832049643944960833086508031880568064941200110067929146195541050823681) (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP3 = N3.frac (4936238949707169613444648939566044423149241338637054061113089) (109111533276102320298867434019029802967796596249315102143879443696246910721) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (109111533276102320298867434019029802967796596249315102143879443696246910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4936238949707169613444648939566044423149241338637054061113089 : Int) * (170267617126738076929 : Int) * (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 : Int) = (840481643534832049643944960833086508031880568064941200110067929146195541050823681 : Int) * 109111533276102320298867434019029802967796596249315102143879443696246910721 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP3 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (840481643534832049643944960833086508031880568064941200110067929146195541050823681) (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (840481643534832049643944960833086508031880568064941200110067929146195541050823681 : Int) * 521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 = (840481643534832049643944960833086508031880568064941200110067929146195541050823681 : Int) * 521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP3 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 3 q11EdgeS000G038082P06LogP3 q11EdgeS000G038082P06LogP4 q11EdgeS000G038082P06LogP3_exact hBridge19
theorem q11EdgeS000G038082P06LogP5_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P06LogP5 := by
  have hBridge1 : q11EdgeS000G038082P06LogP5 = N3.frac (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649) (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP4 = N3.frac (840481643534832049643944960833086508031880568064941200110067929146195541050823681) (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (840481643534832049643944960833086508031880568064941200110067929146195541050823681 : Int) * (170267617126738076929 : Int) * (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 : Int) = (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649 : Int) * 521387816077903611169489326518405441695436159575148002783738892533832607999527299134539292799964161 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP4 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649) (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649 : Int) * 2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 = (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649 : Int) * 2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP4 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 4 q11EdgeS000G038082P06LogP4 q11EdgeS000G038082P06LogP5 q11EdgeS000G038082P06LogP4_exact hBridge19
theorem q11EdgeS000G038082P06LogP6_exact : (q11EdgeS000G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P06LogP6 := by
  have hBridge1 : q11EdgeS000G038082P06LogP6 = N3.frac (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921) (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841) := rfl
  have hBridge2 : q11EdgeS000G038082P06LogP5 = N3.frac (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649) (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201) := rfl
  have hBridge3 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hInt4 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge8 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge10 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge9.trans hBridge8
  have hInt11 : (2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (143106806683440336783830106759077017982545274136480295207816142491258931862295675820414246181392955649 : Int) * (170267617126738076929 : Int) * (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 : Int) = (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921 : Int) * 2491443815261879100262919200289555508786963815209261369519224662815270170767950712280078597834517388364202349348783014099201 * 4778484917433547908752641 := rfl
  have hBridge15 : (q11EdgeS000G038082P06LogP5 * (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921) (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921 : Int) * 11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 = (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921 : Int) * 11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 := rfl
  have hBridge19 : (q11EdgeS000G038082P06LogP5 * (q11EdgeS000G038082P06LogY ^ 2)) = q11EdgeS000G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06LogY ^ 2) 5 q11EdgeS000G038082P06LogP5 q11EdgeS000G038082P06LogP6 q11EdgeS000G038082P06LogP5_exact hBridge19
def q11EdgeS000G038082P06LogPositive : QI := ⟨((748996674509 : Rat) / 1099511627776), ((748996674511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P06LogPositive_exact : logPos q11EdgeS000G038082P06LogArgument q11EdgeS000G038082P06LogK = q11EdgeS000G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P06LogArgument q11EdgeS000G038082P06LogK q11EdgeS000G038082P06LogDown q11EdgeS000G038082P06LogUp q11EdgeS000G038082P06LogY q11EdgeS000G038082P06LogH0 q11EdgeS000G038082P06LogP6 q11EdgeS000G038082P06LogPositive
    q11EdgeS000G038082P06LogDown_exact q11EdgeS000G038082P06LogUp_exact q11EdgeS000G038082P06LogY_exact q11EdgeS000G038082P06LogH0_exact q11EdgeS000G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06LogDown = N3.frac (1086462964353) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P06LogUp = N3.frac (543231482177) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P06LogY = N3.frac (-13048663423) (2185974592129) := rfl
  have hBridge7 : q11EdgeS000G038082P06LogH0 = N3.frac (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908) (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465) := rfl
  have hBridge8 : q11EdgeS000G038082P06LogP6 = N3.frac (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921) (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086462964353 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086462964352 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185974592129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185974592128 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13048663423 : Int) * 1 < (0 : Int) * 2185974592129 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13048663422 rfl
  have hBridge16 : q11EdgeS000G038082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P06LogY) = N3.frac (13048663423) (2185974592129) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13048663423) (2185974592129))
  have hInt18 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13048663423 : Int) * (8632955357732109564648359608471984754358385999734208890096595342880768035124850557862328129821190880174419167131976169997804908 : Int) * (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) = (-112648528808830858308855503880018988384409911228047059266044870587480421310081216712719306137221768968433119246425141263157986893309480084 : Int) * 2185974592129 * 8632852819882411082411015029003309837946829619700090645384113456654911141710949218050472341496602750681961140493533143853731465 := rfl
  have hBridge22 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0) = N3.frac (-112648528808830858308855503880018988384409911228047059266044870587480421310081216712719306137221768968433119246425141263157986893309480084) (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-112648528808830858308855503880018988384409911228047059266044870587480421310081216712719306137221768968433119246425141263157986893309480084 : Int) * (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) = (-225297057617661716617711007760037976768819822456094118532089741174960842620162433425438612274443537936866238492850282526315973786618960168 : Int) * 1 * 18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) = N3.frac (-225297057617661716617711007760037976768819822456094118532089741174960842620162433425438612274443537936866238492850282526315973786618960168) (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26024741663777446394482127246488780822222228752322304042153914987433719833623270825022521348342988628404995104562807631339870585666979013200358123722038791311489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13048663423 : Int) * (24366454968606140980369589164414365485052317395937971965226008055459933967303657087768452246828834220126843334421647121921 : Int) * (26024741663777446394482127246488780822222228752322304042153914987433719833623270825022521348342988628404995104562807631339870585666979013200358123722038791311489 : Int) = (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 2185974592129 * 11905326693861983941565379053603769848532321112111825780402981674620367773056551328066957800679849380480491208966816877523501978776177494536144739841 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) = N3.frac (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583) (26024741663777446394482127246488780822222228752322304042153914987433719833623270825022521348342988628404995104562807631339870585666979013200358123722038791311489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185974592129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13048663423 : Int) * (-13048663423 : Int) * (4778484917433547908752641 : Int) = (170267617126738076929 : Int) * 2185974592129 * 2185974592129 := rfl
  have hBridge37 : (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) = N3.frac (170267617126738076929) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P06LogY ^ 2) = (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogY) := pow_two q11EdgeS000G038082P06LogY
  have hBridge39 : (q11EdgeS000G038082P06LogY ^ 2) = N3.frac (170267617126738076929) (4778484917433547908752641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4778484917433547908752641 - (170267617126738076929 : Int) * 1) * (4778484917433547908752641 : Int) = (4778314649816421170675712 : Int) * 1 * 4778484917433547908752641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2)) = N3.frac (4778314649816421170675712) (4778484917433547908752641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26024741663777446394482127246488780822222228752322304042153914987433719833623270825022521348342988628404995104562807631339870585666979013200358123722038791311489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4778484917433547908752641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26023814346683012570963179319732590408891955165253374158785853321763472334661938422741539950805043820551462642855531753328476725910724798890350935336656146792448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4778314649816421170675712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 4778484917433547908752641 * (26023814346683012570963179319732590408891955165253374158785853321763472334661938422741539950805043820551462642855531753328476725910724798890350935336656146792448 : Int) = (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 26024741663777446394482127246488780822222228752322304042153914987433719833623270825022521348342988628404995104562807631339870585666979013200358123722038791311489 * (4778314649816421170675712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))) = N3.frac (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583) (26023814346683012570963179319732590408891955165253374158785853321763472334661938422741539950805043820551462642855531753328476725910724798890350935336656146792448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26023814346683012570963179319732590408891955165253374158785853321763472334661938422741539950805043820551462642855531753328476725910724798890350935336656146792448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * (13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 : Int) = (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 1 * 26023814346683012570963179319732590408891955165253374158785853321763472334661938422741539950805043820551462642855531753328476725910724798890350935336656146792448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2)))) = N3.frac (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583) (13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G038082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G038082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G038082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((543231482177 : Int) * 1099511627776 - (1086462964353 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086462964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086462964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086462964353 : Int) = (1 : Int) * 1099511627776 * (1086462964353 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) / q11EdgeS000G038082P06LogDown) = N3.frac (1) (1086462964353) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-225297057617661716617711007760037976768819822456094118532089741174960842620162433425438612274443537936866238492850282526315973786618960168 : Int) * 13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 - (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985) * (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) = (-179423371829167884861816660028986474954615082494327699824977681491320901193842237114693630433529432726689289352880016778046462836325629510406015079044430424738301 : Int) * 18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 * 13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) = N3.frac (-179423371829167884861816660028986474954615082494327699824977681491320901193842237114693630433529432726689289352880016778046462836325629510406015079044430424738301) (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-179423371829167884861816660028986474954615082494327699824977681491320901193842237114693630433529432726689289352880016778046462836325629510406015079044430424738301 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) * (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Int) = (976344513756864607090136285620471381857329917389902466796764645846883842094673373161443564817981861655299797287246618884479729539077725179137172899650806115056510554981969303699 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogK : Rat) * L2.lo)) = N3.frac (976344513756864607090136285620471381857329917389902466796764645846883842094673373161443564817981861655299797287246618884479729539077725179137172899650806115056510554981969303699) (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-225297057617661716617711007760037976768819822456094118532089741174960842620162433425438612274443537936866238492850282526315973786618960168 : Int) * 13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 + (317949669697027565103730019151230864120555827245762423559444039241583395801150508175298903526517576829899871038319103659223774195583 : Int) * 18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985) * (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) = (-179423371829167884861816659294522737954481407104711355585634385372836940256131038692377899785471788426031615467939549631790860359256927411888885626237512032941571 : Int) * 18871196921852141067614527983962399328396833964712561831847865789947479703706329936141312761238831799361139480688178779897803722438068638985 * 13011907173341506285481589659866295204445977582626687079392926660881736167330969211370769975402521910275731321427765876664238362955362399445175467668328073396224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) = N3.frac (-179423371829167884861816659294522737954481407104711355585634385372836940256131038692377899785471788426031615467939549631790860359256927411888885626237512032941571) (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086462964353 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-179423371829167884861816659294522737954481407104711355585634385372836940256131038692377899785471788426031615467939549631790860359256927411888885626237512032941571 : Int) * 1086462964353 + (1 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) * (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) = (-179423371815335151231398600434493652527179806232748600856950443637043543380999880354663987113230686475050796007928724626931101181279370213365396996504169204643331 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 * 1086462964353 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) / q11EdgeS000G038082P06LogDown)) = N3.frac (-179423371815335151231398600434493652527179806232748600856950443637043543380999880354663987113230686475050796007928724626931101181279370213365396996504169204643331) (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-179423371815335151231398600434493652527179806232748600856950443637043543380999880354663987113230686475050796007928724626931101181279370213365396996504169204643331 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720) * (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Int) = (976344513758183799370471407955876947327755190552622638718414802055133046862810464517086651117264509330887616640974074496422386183068750043771478223418821479842100504127946221421 : Int) * 15028752785209439759731236057145570961135104107933823576698830293318405273267269439133239321589912806368469676249069587547195309213443571359177665156918924772638720 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) / q11EdgeS000G038082P06LogDown)) + ((q11EdgeS000G038082P06LogK : Rat) * L2.hi)) = N3.frac (976344513758183799370471407955876947327755190552622638718414802055133046862810464517086651117264509330887616640974074496422386183068750043771478223418821479842100504127946221421) (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748996674509 : Int) * 1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 ≤ (976344513756864607090136285620471381857329917389902466796764645846883842094673373161443564817981861655299797287246618884479729539077725179137172899650806115056510554981969303699 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1173548437983225054926137386073377118711608921218570462999578152609189668551071022265178134798920236092023880548509220980085895616378131626091664888532945286750215440152787943424 rfl
  have hInt115 : (976344513756864607090136285620471381857329917389902466796764645846883842094673373161443564817981861655299797287246618884479729539077725179137172899650806115056510554981969303699 : Int) * 1099511627776 < ((748996674509 : Int)+1) * 1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259705115904088764933485193228988275988928198449801078662526481992251264034384818716614250454024024158875403456567148071579916800980607402760575212033816185249784559847212056575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogK : Rat) * L2.lo))) = N3.frac (748996674509) 1099511627776 := root129_rdn_cert (748996674509 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748996674511 : Int)-1) * 1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 < (976344513758183799370471407955876947327755190552622638718414802055133046862810464517086651117264509330887616640974074496422386183068750043771478223418821479842100504127946221421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190762135596714908852382734288043006122975751114332109874228691679702711530763521488093596442642011096235649493289444132853161247574494104392700328348618028708357286392229789695 rfl
  have hInt119 : (976344513758183799370471407955876947327755190552622638718414802055133046862810464517086651117264509330887616640974074496422386183068750043771478223418821479842100504127946221421 : Int) * 1099511627776 ≤ (748996674511 : Int) * 1433253553887313819859622579302365394700537119668371541662104634601440932585455840981792385252944260250899284005076369051665812417358739028852240100566761472000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 242491418290598911007239845014322388577561368554039431787875942921738221054692319493698788810302249154663634511786924918812651169784244924459539772218143443291642713607770210304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) / q11EdgeS000G038082P06LogDown)) + ((q11EdgeS000G038082P06LogK : Rat) * L2.hi))) = N3.frac (748996674511) 1099511627776 := root129_rup_cert (748996674511 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P06LogPositive.lo = N3.frac (748996674509) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G038082P06LogPositive.hi = N3.frac (748996674511) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748996674509 : Int) * 1099511627776 = (748996674509 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogK : Rat) * L2.lo))) = q11EdgeS000G038082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748996674511 : Int) * 1099511627776 = (748996674511 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P06LogY * q11EdgeS000G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P06LogY) * q11EdgeS000G038082P06LogP6) / ((1 : Rat) - (q11EdgeS000G038082P06LogY ^ 2))))) + ((q11EdgeS000G038082P06LogUp - q11EdgeS000G038082P06LogDown) / q11EdgeS000G038082P06LogDown)) + ((q11EdgeS000G038082P06LogK : Rat) * L2.hi))) = q11EdgeS000G038082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P06LogValue : QI := ⟨((748996674509 : Rat) / 1099511627776), ((748996674511 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P06LogValue_exact : logI q11EdgeS000G038082P06LogArgument = q11EdgeS000G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P06LogArgument q11EdgeS000G038082P06LogK q11EdgeS000G038082P06LogPositive q11EdgeS000G038082P06LogValue q11EdgeS000G038082P06LogK_exact q11EdgeS000G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06LogArgument = N3.frac (193331505214978935680712915776489457187681) (97826729936379579405966631294842025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97826729936379579405966631294842025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97826729936379579405966631294842024999999 rfl
  have hInt7 : (0 : Int) * 97826729936379579405966631294842025000000 < (193331505214978935680712915776489457187681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193331505214978935680712915776489457187680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P06LogPositive.lo = N3.frac (748996674509) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082P06LogPositive.hi = N3.frac (748996674511) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082P06LogValue.lo = N3.frac (748996674509) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082P06LogValue.hi = N3.frac (748996674511) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748996674509 : Int) * 1099511627776 = (748996674509 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082P06LogPositive.lo = q11EdgeS000G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748996674511 : Int) * 1099511627776 = (748996674511 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082P06LogPositive.hi = q11EdgeS000G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P06AtanMagnitude : Rat := ((439186399168186108209 : Rat) / 21137928012500000000)
def q11EdgeS000G038082P06AtanReduced : Rat := ((21137928012500000000 : Rat) / 439186399168186108209)
def q11EdgeS000G038082P06AtanRatio : Rat := ((21137928012500000000 : Rat) / 439186399168186108209)
def q11EdgeS000G038082P06AtanDown : Rat := ((52919210797 : Rat) / 1099511627776)
def q11EdgeS000G038082P06AtanUp : Rat := ((26459605399 : Rat) / 549755813888)
def q11EdgeS000G038082P06AtanIndex : Nat := 0
theorem q11EdgeS000G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P06AtanArgument = q11EdgeS000G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P06AtanArgument = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (0 : Int) * 21137928012500000000 ≤ (439186399168186108209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439186399168186108209 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P06AtanMagnitude = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439186399168186108209 : Int) * 21137928012500000000 = (439186399168186108209 : Int) * 21137928012500000000 := rfl
  have hBridge11 : q11EdgeS000G038082P06AtanArgument = q11EdgeS000G038082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P06AtanMagnitude = q11EdgeS000G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P06AtanMagnitude = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt5 : (1 : Int) * 21137928012500000000 < (439186399168186108209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418048471155686108208 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21137928012500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21137928012500000000 * (439186399168186108209 : Int) = (21137928012500000000 : Int) * 1 * (439186399168186108209 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P06AtanMagnitude) = N3.frac (21137928012500000000) (439186399168186108209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P06AtanReduced = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hInt14 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21137928012500000000 : Int) * 439186399168186108209 = (21137928012500000000 : Int) * 439186399168186108209 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P06AtanMagnitude) = q11EdgeS000G038082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P06AtanIndex_exact : atIdx q11EdgeS000G038082P06AtanReduced = q11EdgeS000G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P06AtanReduced = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (439186399168186108209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439186399168186108208 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21137928012500000000 : Int) * 8 < (1 : Int) * 439186399168186108209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270082975068186108208 rfl
  have hBridge13 : q11EdgeS000G038082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P06AtanIndex]
theorem q11EdgeS000G038082P06AtanRatio_exact : (q11EdgeS000G038082P06AtanReduced - (q11EdgeS000G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P06AtanReduced * ((q11EdgeS000G038082P06AtanIndex : Rat) / 4)) = q11EdgeS000G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P06AtanReduced = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21137928012500000000 : Int) * 1 - (0 : Int) * 439186399168186108209) * (439186399168186108209 : Int) = (21137928012500000000 : Int) * 439186399168186108209 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P06AtanReduced - ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (21137928012500000000) (439186399168186108209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21137928012500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 439186399168186108209 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P06AtanReduced * ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P06AtanReduced * ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21137928012500000000 : Int) * 1 * (439186399168186108209 : Int) = (21137928012500000000 : Int) * 439186399168186108209 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P06AtanReduced - ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P06AtanReduced * ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21137928012500000000) (439186399168186108209) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P06AtanRatio = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hInt35 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (439186399168186108209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21137928012500000000 : Int) * 439186399168186108209 = (21137928012500000000 : Int) * 439186399168186108209 := rfl
  have hBridge38 : ((q11EdgeS000G038082P06AtanReduced - ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P06AtanReduced * ((q11EdgeS000G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P06AtanDown_exact : rdn q11EdgeS000G038082P06AtanRatio = q11EdgeS000G038082P06AtanDown := by
  have hBridge1 : q11EdgeS000G038082P06AtanRatio = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hInt2 : 0 < (439186399168186108209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52919210797 : Int) * 439186399168186108209 ≤ (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79157358760876867427 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 < ((52919210797 : Int)+1) * 439186399168186108209 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360029040407309240781 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P06AtanRatio) = N3.frac (52919210797) 1099511627776 := root129_rdn_cert (52919210797 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52919210797 : Int) * 1099511627776 = (52919210797 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P06AtanRatio) = q11EdgeS000G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P06AtanUp_exact : rup q11EdgeS000G038082P06AtanRatio = q11EdgeS000G038082P06AtanUp := by
  have hBridge1 : q11EdgeS000G038082P06AtanRatio = N3.frac (21137928012500000000) (439186399168186108209) := rfl
  have hInt2 : 0 < (439186399168186108209 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52919210798 : Int)-1) * 439186399168186108209 < (21137928012500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79157358760876867426 rfl
  have hInt4 : (21137928012500000000 : Int) * 1099511627776 ≤ (52919210798 : Int) * 439186399168186108209 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360029040407309240782 rfl
  have hBridge5 : (rup q11EdgeS000G038082P06AtanRatio) = N3.frac (52919210798) 1099511627776 := root129_rup_cert (52919210798 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P06AtanUp = N3.frac (26459605399) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52919210798 : Int) * 549755813888 = (26459605399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P06AtanRatio) = q11EdgeS000G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P06AtanH0 : Rat := ((8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G038082P06AtanH1 : Rat := ((2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G038082P06AtanH2 : Rat := ((1222402697487687405917820264933282206597874352687679130930545457128454243613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G038082P06AtanH3 : Rat := ((144428470539612356747712972557992383570822218266159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G038082P06AtanH4 : Rat := ((13272980029918525029391055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P06AtanP1 : Rat := ((2800442871377321375209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082P06AtanP2 : Rat := ((7842480275848056551702291790267610959793681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082P06AtanP3 : Rat := ((21962417982415938892151972325235069442816447156778503121828254329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082P06AtanP4 : Rat := ((61504496877065809183338681989821533755504667418106693620934322146159675148730087529761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082P06AtanP5 : Rat := ((172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082P06AtanP6 : Rat := ((482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082P06AtanH6_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 6 0 = q11EdgeS000G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P06AtanH5_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 5 1 = q11EdgeS000G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2800442871377321375209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH6)) = q11EdgeS000G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 5 0 q11EdgeS000G038082P06AtanH6 q11EdgeS000G038082P06AtanH5 q11EdgeS000G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_43e82b761ce6dffa : q11EdgeS000G038082P06AtanH4 = N3.frac (13272980029918525029391055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanH4_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 4 2 = q11EdgeS000G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH4 = N3.frac (13272980029918525029391055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43e82b761ce6dffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2800442871377321375209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2800442871377321375209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH5) = N3.frac (-2800442871377321375209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2800442871377321375209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13272980029918525029391055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH5)) = N3.frac (13272980029918525029391055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13272980029918525029391055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13272980029918525029391055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH5)) = q11EdgeS000G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 4 1 q11EdgeS000G038082P06AtanH5 q11EdgeS000G038082P06AtanH4 q11EdgeS000G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb8a7d81c7e05e84 : q11EdgeS000G038082P06AtanH3 = N3.frac (144428470539612356747712972557992383570822218266159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanH3_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 3 3 = q11EdgeS000G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH3 = N3.frac (144428470539612356747712972557992383570822218266159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb8a7d81c7e05e84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH4 = N3.frac (13272980029918525029391055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43e82b761ce6dffa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2800442871377321375209 : Int) * (13272980029918525029391055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-37170222306718879207403697274233625016443355495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH4) = N3.frac (-37170222306718879207403697274233625016443355495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-37170222306718879207403697274233625016443355495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144428470539612356747712972557992383570822218266159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH4)) = N3.frac (144428470539612356747712972557992383570822218266159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144428470539612356747712972557992383570822218266159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144428470539612356747712972557992383570822218266159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH4)) = q11EdgeS000G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 3 2 q11EdgeS000G038082P06AtanH4 q11EdgeS000G038082P06AtanH3 q11EdgeS000G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5dcb9d14b1eeb2d7 : q11EdgeS000G038082P06AtanH2 = N3.frac (1222402697487687405917820264933282206597874352687679130930545457128454243613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanH2_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 2 4 = q11EdgeS000G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH2 = N3.frac (1222402697487687405917820264933282206597874352687679130930545457128454243613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dcb9d14b1eeb2d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH3 = N3.frac (144428470539612356747712972557992383570822218266159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb8a7d81c7e05e84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2800442871377321375209 : Int) * (144428470539612356747712972557992383570822218266159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-404463680746586896680980616312064974114397569424961409545528073466252231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH3) = N3.frac (-404463680746586896680980616312064974114397569424961409545528073466252231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-404463680746586896680980616312064974114397569424961409545528073466252231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222402697487687405917820264933282206597874352687679130930545457128454243613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH3)) = N3.frac (1222402697487687405917820264933282206597874352687679130930545457128454243613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222402697487687405917820264933282206597874352687679130930545457128454243613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222402697487687405917820264933282206597874352687679130930545457128454243613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH3)) = q11EdgeS000G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 2 3 q11EdgeS000G038082P06AtanH3 q11EdgeS000G038082P06AtanH2 q11EdgeS000G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8a13a1baf9dd8e2 : q11EdgeS000G038082P06AtanH1 = N3.frac (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanH1_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 1 5 = q11EdgeS000G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH1 = N3.frac (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8a13a1baf9dd8e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH2 = N3.frac (1222402697487687405917820264933282206597874352687679130930545457128454243613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5dcb9d14b1eeb2d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2800442871377321375209 : Int) * (1222402697487687405917820264933282206597874352687679130930545457128454243613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3423268920131802473054288394137763193302481155565550715762227396510059197523919040287489064790117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH2) = N3.frac (-3423268920131802473054288394137763193302481155565550715762227396510059197523919040287489064790117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3423268920131802473054288394137763193302481155565550715762227396510059197523919040287489064790117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH2)) = N3.frac (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH2)) = q11EdgeS000G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 1 4 q11EdgeS000G038082P06AtanH2 q11EdgeS000G038082P06AtanH1 q11EdgeS000G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8332f2fd57fe4e31 : q11EdgeS000G038082P06AtanH0 = N3.frac (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanH0_exact : hsum (-q11EdgeS000G038082P06AtanDown ^ 2) 0 6 = q11EdgeS000G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge8 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (-2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P06AtanH0 = N3.frac (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8332f2fd57fe4e31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P06AtanH1 = N3.frac (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b8a13a1baf9dd8e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2800442871377321375209 : Int) * (2463641757568519342693195782231694929172821242166368398573070829638153724079115916236233721346955163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-6899287997610254983258837570988931912967618792324611741664184519957133224912691926631670631467056862833365794928022754067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH1) = N3.frac (-6899287997610254983258837570988931912967618792324611741664184519957133224912691926631670631467056862833365794928022754067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-6899287997610254983258837570988931912967618792324611741664184519957133224912691926631670631467056862833365794928022754067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH1)) = N3.frac (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P06AtanDown ^ 2)) * q11EdgeS000G038082P06AtanH1)) = q11EdgeS000G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P06AtanDown ^ 2) 0 5 q11EdgeS000G038082P06AtanH1 q11EdgeS000G038082P06AtanH0 q11EdgeS000G038082P06AtanH1_exact hBridge33
theorem q11EdgeS000G038082P06AtanP0_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a1d0ea6a6e5afd65 : q11EdgeS000G038082P06AtanP1 = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP1_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP1 = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1d0ea6a6e5afd65
  have hBridge2 : q11EdgeS000G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP0 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2800442871377321375209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2800442871377321375209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP0 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 0 q11EdgeS000G038082P06AtanP0 q11EdgeS000G038082P06AtanP1 q11EdgeS000G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_299216fdac4efd70 : q11EdgeS000G038082P06AtanP2 = N3.frac (7842480275848056551702291790267610959793681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP2_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP2 = N3.frac (7842480275848056551702291790267610959793681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299216fdac4efd70
  have hBridge2 : q11EdgeS000G038082P06AtanP1 = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a1d0ea6a6e5afd65
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2800442871377321375209 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (7842480275848056551702291790267610959793681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP1 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (7842480275848056551702291790267610959793681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7842480275848056551702291790267610959793681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (7842480275848056551702291790267610959793681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP1 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 1 q11EdgeS000G038082P06AtanP1 q11EdgeS000G038082P06AtanP2 q11EdgeS000G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9dec6fd1027476e6 : q11EdgeS000G038082P06AtanP3 = N3.frac (21962417982415938892151972325235069442816447156778503121828254329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP3_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP3 = N3.frac (21962417982415938892151972325235069442816447156778503121828254329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dec6fd1027476e6
  have hBridge2 : q11EdgeS000G038082P06AtanP2 = N3.frac (7842480275848056551702291790267610959793681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_299216fdac4efd70
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7842480275848056551702291790267610959793681 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (21962417982415938892151972325235069442816447156778503121828254329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP2 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (21962417982415938892151972325235069442816447156778503121828254329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21962417982415938892151972325235069442816447156778503121828254329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (21962417982415938892151972325235069442816447156778503121828254329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP2 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 2 q11EdgeS000G038082P06AtanP2 q11EdgeS000G038082P06AtanP3 q11EdgeS000G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6bc663a746857b3f : q11EdgeS000G038082P06AtanP4 = N3.frac (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP4_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP4 = N3.frac (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bc663a746857b3f
  have hBridge2 : q11EdgeS000G038082P06AtanP3 = N3.frac (21962417982415938892151972325235069442816447156778503121828254329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9dec6fd1027476e6
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21962417982415938892151972325235069442816447156778503121828254329 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP3 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP3 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 3 q11EdgeS000G038082P06AtanP3 q11EdgeS000G038082P06AtanP4 q11EdgeS000G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_fcd6486a2483bced : q11EdgeS000G038082P06AtanP5 = N3.frac (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP5_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP5 = N3.frac (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcd6486a2483bced
  have hBridge2 : q11EdgeS000G038082P06AtanP4 = N3.frac (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bc663a746857b3f
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (61504496877065809183338681989821533755504667418106693620934322146159675148730087529761 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP4 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP4 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 4 q11EdgeS000G038082P06AtanP4 q11EdgeS000G038082P06AtanP5 q11EdgeS000G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9918d719b1fe0301 : q11EdgeS000G038082P06AtanP6 = N3.frac (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanP6_exact : (q11EdgeS000G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P06AtanP6 = N3.frac (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9918d719b1fe0301
  have hBridge2 : q11EdgeS000G038082P06AtanP5 = N3.frac (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fcd6486a2483bced
  have hBridge3 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (52919210797 : Int) * (52919210797 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2800442871377321375209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P06AtanDown ^ 2) = (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanDown) := pow_two q11EdgeS000G038082P06AtanDown
  have hBridge10 : (q11EdgeS000G038082P06AtanDown ^ 2) = N3.frac (2800442871377321375209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (172239829837027670068519260890783541466293884535371501952144891837569248481594231251144731020515362235095049 : Int) * (2800442871377321375209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P06AtanP5 * (q11EdgeS000G038082P06AtanDown ^ 2)) = N3.frac (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P06AtanP5 * (q11EdgeS000G038082P06AtanDown ^ 2)) = q11EdgeS000G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P06AtanDown ^ 2) 5 q11EdgeS000G038082P06AtanP5 q11EdgeS000G038082P06AtanP6 q11EdgeS000G038082P06AtanP5_exact hBridge19
def q11EdgeS000G038082P06AtanSeries : QI := ⟨((7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Rat) / (45045 * 2 ^ 520)), ((7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P06AtanShifted : QI := ⟨((7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Rat) / (45045 * 2 ^ 520)), ((7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G038082P06AtanPositive : QI := ⟨((4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G038082P06AtanValue : QI := ⟨((837115210319 : Rat) / 549755813888), ((52319700645 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_06e8c7e12dde5807 : q11EdgeS000G038082P06AtanSeries.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03e72846c5721b0b : q11EdgeS000G038082P06AtanSeries.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanSeries_exact : atser q11EdgeS000G038082P06AtanRatio = q11EdgeS000G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P06AtanRatio q11EdgeS000G038082P06AtanDown q11EdgeS000G038082P06AtanUp q11EdgeS000G038082P06AtanH0 q11EdgeS000G038082P06AtanP6 q11EdgeS000G038082P06AtanSeries
    q11EdgeS000G038082P06AtanDown_exact q11EdgeS000G038082P06AtanUp_exact q11EdgeS000G038082P06AtanH0_exact q11EdgeS000G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06AtanDown = N3.frac (52919210797) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P06AtanUp = N3.frac (26459605399) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P06AtanH0 = N3.frac (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8332f2fd57fe4e31
  have hBridge7 : q11EdgeS000G038082P06AtanP6 = N3.frac (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9918d719b1fe0301
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (52919210797 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52919210797 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (52919210797 : Int) * (8940596539573528008174501093419447212639462953360934860216570485893386877063442047465089478484210529062571125090642041793773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (473129312928620281145569962522970716584881822789779491492786422615400855015593814052198349610372733023589096171477141941755157388967081 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) = N3.frac (473129312928620281145569962522970716584881822789779491492786422615400855015593814052198349610372733023589096171477141941755157388967081) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (52919210797 : Int) * (482347803634346999932996276507022693081030291957583554811879778625878030574484327510837443036017895481409814449902526851507240241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) = N3.frac (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat)) = N3.frac (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((473129312928620281145569962522970716584881822789779491492786422615400855015593814052198349610372733023589096171477141941755157388967081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) - ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat))) = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((473129312928620281145569962522970716584881822789779491492786422615400855015593814052198349610372733023589096171477141941755157388967081 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (25525465097995971598898774832291232746017675422045817919830469684924534499182347137118792950023510674445039765619048414557864363485200082077 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7435717151407202422206709702308303769647851620535512937512656656223712585806001576442310285002774405857211773186164103896684591105004864841598834999138332496133 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) + ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat))) = N3.frac (7435717151407202422206709702308303769647851620535512937512656656223712585806001576442310285002774405857211773186164103896684591105004864841598834999138332496133) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((26459605399 : Int) * 1099511627776 - (52919210797 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082P06AtanUp - q11EdgeS000G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((7435717151407202422206709702308303769647851620535512937512656656223712585806001576442310285002774405857211773186164103896684591105004864841598834999138332496133 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) + ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P06AtanUp - q11EdgeS000G038082P06AtanDown)) = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P06AtanSeries.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06e8c7e12dde5807
  have hBridge52 : q11EdgeS000G038082P06AtanSeries.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e72846c5721b0b
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) - ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat))) = q11EdgeS000G038082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanH0) + ((q11EdgeS000G038082P06AtanDown * q11EdgeS000G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P06AtanUp - q11EdgeS000G038082P06AtanDown)) = q11EdgeS000G038082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_35f9fe17e2772de7 : q11EdgeS000G038082P06AtanShifted.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_358156252a67ffb2 : q11EdgeS000G038082P06AtanShifted.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanShifted_exact : atanS q11EdgeS000G038082P06AtanReduced = q11EdgeS000G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P06AtanReduced q11EdgeS000G038082P06AtanRatio q11EdgeS000G038082P06AtanIndex q11EdgeS000G038082P06AtanSeries q11EdgeS000G038082P06AtanShifted
    q11EdgeS000G038082P06AtanIndex_exact q11EdgeS000G038082P06AtanRatio_exact q11EdgeS000G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06AtanSeries.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_06e8c7e12dde5807
  have hBridge5 : q11EdgeS000G038082P06AtanSeries.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03e72846c5721b0b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P06AtanSeries.lo) = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P06AtanSeries.hi) = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P06AtanShifted.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f9fe17e2772de7
  have hBridge17 : q11EdgeS000G038082P06AtanShifted.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358156252a67ffb2
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P06AtanSeries.lo) = q11EdgeS000G038082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P06AtanSeries.hi) = q11EdgeS000G038082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d533d667f05c1722 : q11EdgeS000G038082P06AtanPositive.lo = N3.frac (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4a7686b0608d7d6 : q11EdgeS000G038082P06AtanPositive.hi = N3.frac (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P06AtanPositive_exact : atanP q11EdgeS000G038082P06AtanMagnitude = q11EdgeS000G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P06AtanMagnitude q11EdgeS000G038082P06AtanReduced q11EdgeS000G038082P06AtanShifted q11EdgeS000G038082P06AtanPositive
    q11EdgeS000G038082P06AtanReduced_exact q11EdgeS000G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06AtanMagnitude = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (1 : Int) * 21137928012500000000 < (439186399168186108209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418048471155686108208 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P06AtanShifted.lo = N3.frac (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35f9fe17e2772de7
  have hBridge24 : q11EdgeS000G038082P06AtanShifted.hi = N3.frac (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_358156252a67ffb2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7435717151547821585655693572370887816863884796777958540849000281714163311052326446417446627361093594269706769027058508009048352433330318906072375810760173474053 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P06AtanShifted.hi) = N3.frac (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (7435717151407202245315236573196220589279342032757270007610165981446194401380846659915286205669108745623976629523235129992559015364999351955598796046701763702523 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P06AtanShifted.lo) = N3.frac (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P06AtanPositive.lo = N3.frac (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d533d667f05c1722
  have hBridge46 : q11EdgeS000G038082P06AtanPositive.hi = N3.frac (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a7686b0608d7d6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P06AtanShifted.hi) = q11EdgeS000G038082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P06AtanShifted.lo) = q11EdgeS000G038082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P06AtanValue_exact : atanI q11EdgeS000G038082P06AtanArgument = q11EdgeS000G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P06AtanArgument q11EdgeS000G038082P06AtanMagnitude q11EdgeS000G038082P06AtanPositive q11EdgeS000G038082P06AtanValue
    q11EdgeS000G038082P06AtanMagnitude_exact q11EdgeS000G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06AtanArgument = N3.frac (439186399168186108209) (21137928012500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21137928012500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21137928012499999999 rfl
  have hInt7 : (0 : Int) * 21137928012500000000 ≤ (439186399168186108209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439186399168186108209 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P06AtanPositive.lo = N3.frac (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d533d667f05c1722
  have hBridge10 : q11EdgeS000G038082P06AtanPositive.hi = N3.frac (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4a7686b0608d7d6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1674230420638 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2478394818595382964567465026452851420752152048459009944974168267964299324324735411011292677999813601841431918281630172364450672505527107338096196504265570240112748749737951232 rfl
  have hInt13 : (4490449546262247442298463095606899122369165127300965875297324984131174063484410300339503655906533760079483597296680251221350798528017236668203736729654717697676380766497561807 : Int) * 1099511627776 < ((1674230420638 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 470602780058251246127417571419132655479820770821187123871328925553507612856235895483045348176593453335801895448888695607753153916661043263647474001003268159887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P06AtanPositive.lo) = N3.frac (1674230420638) 1099511627776 := root129_rdn_cert (1674230420638 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1674230420640 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2478398544490735271219962170310714177332533444390531716397173202042006940833569336946622434376004098315401245916932760066446983770527951787478006050144642745878453218101428223 rfl
  have hInt17 : (4490449546264929543378661746456739773196819814567453796571864713879048454851119319100178941311356174302494268665046710668999230648052486475107174909389453192726305478887187249 : Int) * 1099511627776 ≤ (1674230420640 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 470599054162898939474920427561269898899439374889665352448323991475799996347401969547715591800402956861832567813586107905756842651660198814265664455124195654121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G038082P06AtanPositive.hi) = N3.frac (1674230420640) 1099511627776 := root129_rup_cert (1674230420640 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P06AtanValue.lo = N3.frac (837115210319) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082P06AtanValue.hi = N3.frac (52319700645) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674230420638 : Int) * 549755813888 = (837115210319 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P06AtanPositive.lo) = q11EdgeS000G038082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674230420640 : Int) * 34359738368 = (52319700645 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P06AtanPositive.hi) = q11EdgeS000G038082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P06 : EV := ⟨⟨((-226223596635 : Rat) / 274877906944), ((-904894386537 : Rat) / 1099511627776)⟩, ⟨((748996674509 : Rat) / 2199023255552), ((748996674511 : Rat) / 2199023255552)⟩, ⟨((837115210319 : Rat) / 549755813888), ((52319700645 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS000G038082P06AtU_exact : edge q11EdgeS000G038082P06U q11EdgeS000G038082Y = q11EdgeS000G038082P06 := by
  refine q11Edge082_exact q11EdgeS000G038082P06U q11EdgeS000G038082Y q11EdgeS000G038082P06LogArgument q11EdgeS000G038082P06AtanArgument q11EdgeS000G038082P06LogValue q11EdgeS000G038082P06AtanValue q11EdgeS000G038082P06
    q11EdgeS000G038082P06LogArgument_exact q11EdgeS000G038082P06AtanArgument_exact q11EdgeS000G038082P06LogValue_exact q11EdgeS000G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P06U = N3.frac (439186399168186108209) (312772648958280205000) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (312772648958280205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312772648958280204999 rfl
  have hInt18 : (0 : Int) * 312772648958280205000 ≤ (439186399168186108209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439186399168186108209 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P06LogValue.lo = N3.frac (748996674509) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082P06LogValue.hi = N3.frac (748996674511) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748996674509 : Int) * (2199023255552 : Int) = (748996674509 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) = N3.frac (748996674509) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748996674511 : Int) * (2199023255552 : Int) = (748996674511 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) = N3.frac (748996674511) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P06AtanValue.lo = N3.frac (837115210319) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082P06AtanValue.hi = N3.frac (52319700645) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748996674509 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450026581043 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450026581043) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (439186399168186108209 : Int) * (-1450026581043 : Int) * (687794328759860197826137948160000 : Int) = (-636831952826431161622224306081987 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636831952826431161622224306081987) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (837115210319 : Int) * (1074678638687281559103340544 : Int) = (110593006586823869756171875 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.lo) = N3.frac (110593006586823869756171875) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636831952826431161622224306081987 : Int) * 1074678638687281559103340544 + (110593006586823869756171875 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (-566052428610863884978274306081987 : Int) * 687794328759860197826137948160000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.lo)) = N3.frac (-566052428610863884978274306081987) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748996674511 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450026581041 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450026581041) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (439186399168186108209 : Int) * (-1450026581041 : Int) * (687794328759860197826137948160000 : Int) = (-636831952825552788823887933865569 : Int) * 312772648958280205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636831952825552788823887933865569) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67167414917955097443958784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (52319700645 : Int) * (67167414917955097443958784 : Int) = (6912062911684748862890625 : Int) * 62554529791656041 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.hi) = N3.frac (6912062911684748862890625) (67167414917955097443958784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67167414917955097443958784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687794328759860197826137948160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636831952825552788823887933865569 : Int) * 67167414917955097443958784 + (6912062911684748862890625 : Int) * 687794328759860197826137948160000) * (687794328759860197826137948160000 : Int) = (-566052428609900960467887933865569 : Int) * 687794328759860197826137948160000 * 67167414917955097443958784 := rfl
  have hBridge77 : ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.hi)) = N3.frac (-566052428609900960467887933865569) (687794328759860197826137948160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-904894386540 : Int) * 687794328759860197826137948160000 ≤ (-566052428610863884978274306081987 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 355788038012523502015138483929088 rfl
  have hInt80 : (-566052428610863884978274306081987 : Int) * 1099511627776 < ((-904894386540 : Int)+1) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332006290747336695810999464230911 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.lo))) = N3.frac (-904894386540) 1099511627776 := root129_rdn_cert (-904894386540 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687794328759860197826137948160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-904894386537 : Int)-1) * 687794328759860197826137948160000 < (-566052428609900960467887933865569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38946076333131040724038719635455 rfl
  have hInt84 : (-566052428609900960467887933865569 : Int) * 1099511627776 ≤ (-904894386537 : Int) * 687794328759860197826137948160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 648848252426729157102099228524544 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.hi))) = N3.frac (-904894386537) 1099511627776 := root129_rup_cert (-904894386537 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P06.g.lo = N3.frac (-226223596635) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-904894386540 : Int) * 274877906944 = (-226223596635 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.lo))) = q11EdgeS000G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P06.g.hi = N3.frac (-904894386537) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-904894386537 : Int) * 1099511627776 = (-904894386537 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P06AtanValue.hi))) = q11EdgeS000G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P06.l.lo = N3.frac (748996674509) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748996674509 : Int) * 2199023255552 = (748996674509 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.lo) = q11EdgeS000G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P06.l.hi = N3.frac (748996674511) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748996674511 : Int) * 2199023255552 = (748996674511 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P06LogValue.hi) = q11EdgeS000G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P06.a.lo = N3.frac (837115210319) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (837115210319 : Int) * 549755813888 = (837115210319 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082P06AtanValue.lo = q11EdgeS000G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P06.a.hi = N3.frac (52319700645) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (52319700645 : Int) * 34359738368 = (52319700645 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS000G038082P06AtanValue.hi = q11EdgeS000G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P06_exact : edge (q11EdgeS000G038082X - pinnedEdge 6) q11EdgeS000G038082Y = q11EdgeS000G038082P06 := by
  rw [q11EdgeS000G038082P06U_exact]
  exact q11EdgeS000G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
