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
def q11EdgeS000G038082P05U : Rat := ((239141490143985566917 : Rat) / 156386324479140102500)
def q11EdgeS000G038082P05LogArgument : Rat := ((57300355308451354092823078640409884884889 : Rat) / 24456682484094894851491657823710506250000)
def q11EdgeS000G038082P05AtanArgument : Rat := ((18395499241845043609 : Rat) / 812997231250000000)
theorem q11EdgeS000G038082P05U_exact : q11EdgeS000G038082X - pinnedEdge 5 = q11EdgeS000G038082P05U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (28 : Int) * 312772648958280205000) * (156386324479140102500 : Int) = (239141490143985566917 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 5) = N3.frac (239141490143985566917) (156386324479140102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P05U = N3.frac (239141490143985566917) (156386324479140102500) := rfl
  have hInt9 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (239141490143985566917 : Int) * 156386324479140102500 = (239141490143985566917 : Int) * 156386324479140102500 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 5) = q11EdgeS000G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P05LogArgument_exact : q11EdgeS000G038082P05U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P05LogArgument := by
  have hBridge1 : q11EdgeS000G038082P05U = N3.frac (239141490143985566917) (156386324479140102500) := rfl
  have hInt2 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239141490143985566917 : Int) * (239141490143985566917 : Int) * (24456682484094894851491657823710506250000 : Int) = (57188652308285946042784016140409884884889 : Int) * 156386324479140102500 * 156386324479140102500 := rfl
  have hBridge6 : (q11EdgeS000G038082P05U * q11EdgeS000G038082P05U) = N3.frac (57188652308285946042784016140409884884889) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05U ^ 2) = (q11EdgeS000G038082P05U * q11EdgeS000G038082P05U) := pow_two q11EdgeS000G038082P05U
  have hBridge8 : (q11EdgeS000G038082P05U ^ 2) = N3.frac (57188652308285946042784016140409884884889) (24456682484094894851491657823710506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((57188652308285946042784016140409884884889 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 24456682484094894851491657823710506250000) * (24456682484094894851491657823710506250000 : Int) = (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P05U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P05LogArgument = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := rfl
  have hInt23 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 = (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 := rfl
  have hBridge26 : ((q11EdgeS000G038082P05U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P05AtanArgument_exact : q11EdgeS000G038082P05U / q11EdgeS000G038082Y = q11EdgeS000G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P05U = N3.frac (239141490143985566917) (156386324479140102500) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (239141490143985566917 : Int) * 62554529791656041 * (812997231250000000 : Int) = (18395499241845043609 : Int) * 156386324479140102500 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P05U / q11EdgeS000G038082Y) = N3.frac (18395499241845043609) (812997231250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P05AtanArgument = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hInt10 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (18395499241845043609 : Int) * 812997231250000000 = (18395499241845043609 : Int) * 812997231250000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P05U / q11EdgeS000G038082Y) = q11EdgeS000G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P05LogK : Int := 1
def q11EdgeS000G038082P05LogDown : Rat := ((1288040742613 : Rat) / 1099511627776)
def q11EdgeS000G038082P05LogUp : Rat := ((644020371307 : Rat) / 549755813888)
def q11EdgeS000G038082P05LogY : Rat := ((188529114837 : Rat) / 2387552370389)
theorem q11EdgeS000G038082P05LogK_exact : logRed q11EdgeS000G038082P05LogArgument = q11EdgeS000G038082P05LogK := by
  have hBridge1 : q11EdgeS000G038082P05LogArgument = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := rfl
  have hInt2 : (24456682484094894851491657823710506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-650809624358525803387105236761205425991 : Int) * 57300355308451354092823078640409884884889 + (1524802995588442450294099778573735970199 : Int) * 24456682484094894851491657823710506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P05LogArgument.num = (57300355308451354092823078640409884884889 : Int) ∧ q11EdgeS000G038082P05LogArgument.den = (24456682484094894851491657823710506250000 : Nat) := N3.canonical hInt2 (-650809624358525803387105236761205425991) (1524802995588442450294099778573735970199) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 57300355308451354092823078640409884884889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (57300355308451354092823078640409884884889 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 57300355308451354092823078640409884884889 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24456682484094894851491657823710506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24456682484094894851491657823710506250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24456682484094894851491657823710506250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48913364968189789702983315647421012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57300355308451354092823078640409884884889 : Int) * 1 * (48913364968189789702983315647421012500000 : Int) = (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P05LogArgument / pow2z (1 : Int)) = N3.frac (57300355308451354092823078640409884884889) (48913364968189789702983315647421012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (48913364968189789702983315647421012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48913364968189789702983315647421012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (57300355308451354092823078640409884884889 : Int) * 3 ≤ (4 : Int) * 48913364968189789702983315647421012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23752393947405096533464026668454395345333 rfl
  have hBridge42 : (q11EdgeS000G038082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (48913364968189789702983315647421012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48913364968189789702983315647421012499999 rfl
  have hInt45 : (2 : Int) * 48913364968189789702983315647421012500000 ≤ (57300355308451354092823078640409884884889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74074335988974482872502604626387629654667 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G038082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 57300355308451354092823078640409884884889 : Int) - (Nat.log2 24456682484094894851491657823710506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G038082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G038082P05LogDown_exact : rdn (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK) = q11EdgeS000G038082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogArgument = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := rfl
  have hInt10 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48913364968189789702983315647421012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57300355308451354092823078640409884884889 : Int) * 1 * (48913364968189789702983315647421012500000 : Int) = (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK) = N3.frac (57300355308451354092823078640409884884889) (48913364968189789702983315647421012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48913364968189789702983315647421012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288040742613 : Int) * 48913364968189789702983315647421012500000 ≤ (57300355308451354092823078640409884884889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10635056956332407043585682864727112576864 rfl
  have hInt18 : (57300355308451354092823078640409884884889 : Int) * 1099511627776 < ((1288040742613 : Int)+1) * 48913364968189789702983315647421012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38278308011857382659397632782693899923135 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK)) = N3.frac (1288040742613) 1099511627776 := root129_rdn_cert (1288040742613 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P05LogDown = N3.frac (1288040742613) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288040742613 : Int) * 1099511627776 = (1288040742613 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK)) = q11EdgeS000G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P05LogUp_exact : rup (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK) = q11EdgeS000G038082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogArgument = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := rfl
  have hInt10 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (48913364968189789702983315647421012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57300355308451354092823078640409884884889 : Int) * 1 * (48913364968189789702983315647421012500000 : Int) = (57300355308451354092823078640409884884889 : Int) * 24456682484094894851491657823710506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK) = N3.frac (57300355308451354092823078640409884884889) (48913364968189789702983315647421012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (48913364968189789702983315647421012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288040742614 : Int)-1) * 48913364968189789702983315647421012500000 < (57300355308451354092823078640409884884889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10635056956332407043585682864727112576863 rfl
  have hInt18 : (57300355308451354092823078640409884884889 : Int) * 1099511627776 ≤ (1288040742614 : Int) * 48913364968189789702983315647421012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38278308011857382659397632782693899923136 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK)) = N3.frac (1288040742614) 1099511627776 := root129_rup_cert (1288040742614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P05LogUp = N3.frac (644020371307) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288040742614 : Int) * 549755813888 = (644020371307 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P05LogArgument / pow2z q11EdgeS000G038082P05LogK)) = q11EdgeS000G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P05LogY_exact : logCoordinate q11EdgeS000G038082P05LogDown = q11EdgeS000G038082P05LogY := by
  have hBridge1 : q11EdgeS000G038082P05LogDown = N3.frac (1288040742613) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288040742613 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188529114837 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P05LogDown - (1 : Rat)) = N3.frac (188529114837) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288040742613 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387552370389 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P05LogDown + (1 : Rat)) = N3.frac (2387552370389) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188529114837 : Int) * 1099511627776 * (2387552370389 : Int) = (188529114837 : Int) * 1099511627776 * (2387552370389 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P05LogDown - (1 : Rat)) / (q11EdgeS000G038082P05LogDown + (1 : Rat))) = N3.frac (188529114837) (2387552370389) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P05LogDown = ((q11EdgeS000G038082P05LogDown - (1 : Rat)) / (q11EdgeS000G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P05LogDown = N3.frac (188529114837) (2387552370389) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt23 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188529114837 : Int) * 2387552370389 = (188529114837 : Int) * 2387552370389 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P05LogDown = q11EdgeS000G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P05LogH0 : Rat := ((331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876 : Rat) / 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055)
def q11EdgeS000G038082P05LogH1 : Rat := ((58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927 : Rat) / 174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365)
def q11EdgeS000G038082P05LogH2 : Rat := ((2046677627831002053106847562609616267333233096983612496115969648812093972896 : Rat) / 10187793383087313838493938744230130185881916840400796014252508480039263603855)
def q11EdgeS000G038082P05LogH3 : Rat := ((359183246029691106168631423680064462127020856448775 : Rat) / 2502086681593618482081468512556827913828069364708157)
def q11EdgeS000G038082P05LogH4 : Rat := ((63024358579122463685953652 : Rat) / 564340225813663131757120779)
def q11EdgeS000G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P05LogP1 : Rat := ((35543227141222733536569 : Rat) / 5700406321350132644011321)
def q11EdgeS000G038082P05LogP2 : Rat := ((1263320995612552371245430003866770534060291761 : Rat) / 32494632228488551715343746916322440439325576165041)
def q11EdgeS000G038082P05LogP3 : Rat := ((44902505099332597315109129607789355042071216196105934955999502908009 : Rat) / 185232606965223887972617068076911457925125760734559927531863790546168429161)
def q11EdgeS000G038082P05LogP4 : Rat := ((1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121 : Rat) / 1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681)
def q11EdgeS000G038082P05LogP5 : Rat := ((56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849 : Rat) / 6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601)
def q11EdgeS000G038082P05LogP6 : Rat := ((2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081 : Rat) / 34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921)
theorem q11EdgeS000G038082P05LogH6_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 6 0 = q11EdgeS000G038082P05LogH6 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P05LogH5_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 5 1 = q11EdgeS000G038082P05LogH5 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5700406321350132644011321 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH6)) = q11EdgeS000G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 5 0 q11EdgeS000G038082P05LogH6 q11EdgeS000G038082P05LogH5 q11EdgeS000G038082P05LogH6_exact hBridge32
theorem q11EdgeS000G038082P05LogH4_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 4 2 = q11EdgeS000G038082P05LogH4 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH4 = N3.frac (63024358579122463685953652) (564340225813663131757120779) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62704469534851459084124531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (1 : Int) * (62704469534851459084124531 : Int) = (35543227141222733536569 : Int) * 5700406321350132644011321 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH5) = N3.frac (35543227141222733536569) (62704469534851459084124531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62704469534851459084124531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (564340225813663131757120779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62704469534851459084124531 + (35543227141222733536569 : Int) * 9) * (564340225813663131757120779 : Int) = (63024358579122463685953652 : Int) * 9 * 62704469534851459084124531 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH5)) = N3.frac (63024358579122463685953652) (564340225813663131757120779) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (564340225813663131757120779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (564340225813663131757120779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63024358579122463685953652 : Int) * 564340225813663131757120779 = (63024358579122463685953652 : Int) * 564340225813663131757120779 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH5)) = q11EdgeS000G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 4 1 q11EdgeS000G038082P05LogH5 q11EdgeS000G038082P05LogH4 q11EdgeS000G038082P05LogH5_exact hBridge32
theorem q11EdgeS000G038082P05LogH3_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 3 3 = q11EdgeS000G038082P05LogH3 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH3 = N3.frac (359183246029691106168631423680064462127020856448775) (2502086681593618482081468512556827913828069364708157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH4 = N3.frac (63024358579122463685953652) (564340225813663131757120779) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (564340225813663131757120779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (357440954513374068868781216079546844832581337815451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (63024358579122463685953652 : Int) * (357440954513374068868781216079546844832581337815451 : Int) = (248898788045291042835743942931088184919931233332 : Int) * 5700406321350132644011321 * 564340225813663131757120779 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH4) = N3.frac (248898788045291042835743942931088184919931233332) (357440954513374068868781216079546844832581337815451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (357440954513374068868781216079546844832581337815451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2502086681593618482081468512556827913828069364708157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 357440954513374068868781216079546844832581337815451 + (248898788045291042835743942931088184919931233332 : Int) * 7) * (2502086681593618482081468512556827913828069364708157 : Int) = (359183246029691106168631423680064462127020856448775 : Int) * 7 * 357440954513374068868781216079546844832581337815451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH4)) = N3.frac (359183246029691106168631423680064462127020856448775) (2502086681593618482081468512556827913828069364708157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2502086681593618482081468512556827913828069364708157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2502086681593618482081468512556827913828069364708157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (359183246029691106168631423680064462127020856448775 : Int) * 2502086681593618482081468512556827913828069364708157 = (359183246029691106168631423680064462127020856448775 : Int) * 2502086681593618482081468512556827913828069364708157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH4)) = q11EdgeS000G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 3 2 q11EdgeS000G038082P05LogH4 q11EdgeS000G038082P05LogH3 q11EdgeS000G038082P05LogH4_exact hBridge32
theorem q11EdgeS000G038082P05LogH2_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 2 4 = q11EdgeS000G038082P05LogH2 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH2 = N3.frac (2046677627831002053106847562609616267333233096983612496115969648812093972896) (10187793383087313838493938744230130185881916840400796014252508480039263603855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH3 = N3.frac (359183246029691106168631423680064462127020856448775) (2502086681593618482081468512556827913828069364708157) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2502086681593618482081468512556827913828069364708157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2037558676617462767698787748846026037176383368080159202850501696007852720771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (359183246029691106168631423680064462127020856448775 : Int) * (2037558676617462767698787748846026037176383368080159202850501696007852720771 : Int) = (1823790242707857081611962752718046031369945780690658653093590560848250425 : Int) * 5700406321350132644011321 * 2502086681593618482081468512556827913828069364708157 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH3) = N3.frac (1823790242707857081611962752718046031369945780690658653093590560848250425) (2037558676617462767698787748846026037176383368080159202850501696007852720771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2037558676617462767698787748846026037176383368080159202850501696007852720771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10187793383087313838493938744230130185881916840400796014252508480039263603855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2037558676617462767698787748846026037176383368080159202850501696007852720771 + (1823790242707857081611962752718046031369945780690658653093590560848250425 : Int) * 5) * (10187793383087313838493938744230130185881916840400796014252508480039263603855 : Int) = (2046677627831002053106847562609616267333233096983612496115969648812093972896 : Int) * 5 * 2037558676617462767698787748846026037176383368080159202850501696007852720771 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH3)) = N3.frac (2046677627831002053106847562609616267333233096983612496115969648812093972896) (10187793383087313838493938744230130185881916840400796014252508480039263603855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10187793383087313838493938744230130185881916840400796014252508480039263603855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10187793383087313838493938744230130185881916840400796014252508480039263603855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2046677627831002053106847562609616267333233096983612496115969648812093972896 : Int) * 10187793383087313838493938744230130185881916840400796014252508480039263603855 = (2046677627831002053106847562609616267333233096983612496115969648812093972896 : Int) * 10187793383087313838493938744230130185881916840400796014252508480039263603855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH3)) = q11EdgeS000G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 2 3 q11EdgeS000G038082P05LogH3 q11EdgeS000G038082P05LogH2 q11EdgeS000G038082P05LogH3_exact hBridge32
theorem q11EdgeS000G038082P05LogH1_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 1 5 = q11EdgeS000G038082P05LogH1 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH1 = N3.frac (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927) (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH2 = N3.frac (2046677627831002053106847562609616267333233096983612496115969648812093972896) (10187793383087313838493938744230130185881916840400796014252508480039263603855) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10187793383087313838493938744230130185881916840400796014252508480039263603855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (2046677627831002053106847562609616267333233096983612496115969648812093972896 : Int) * (58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455 : Int) = (72745527810856232881477478328243397812324499785938544858291890082687628602718208190657495710833824 : Int) * 5700406321350132644011321 * 10187793383087313838493938744230130185881916840400796014252508480039263603855 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH2) = N3.frac (72745527810856232881477478328243397812324499785938544858291890082687628602718208190657495710833824) (58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455 + (72745527810856232881477478328243397812324499785938544858291890082687628602718208190657495710833824 : Int) * 3) * (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 : Int) = (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927 : Int) * 3 * 58074561801559977333723023623815839620711108823587522092028631338446990465026203205388244245879242455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH2)) = N3.frac (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927) (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927 : Int) * 174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 = (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927 : Int) * 174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH2)) = q11EdgeS000G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 1 4 q11EdgeS000G038082P05LogH2 q11EdgeS000G038082P05LogH1 q11EdgeS000G038082P05LogH2_exact hBridge32
theorem q11EdgeS000G038082P05LogH0_exact : hsum (q11EdgeS000G038082P05LogY ^ 2) 0 6 = q11EdgeS000G038082P05LogH0 := by
  have hBridge1 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt2 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge6 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge8 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P05LogH0 = N3.frac (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876) (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P05LogH1 = N3.frac (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927) (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365) := rfl
  have hInt19 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35543227141222733536569 : Int) * (58292798384992546032367456058800569814148082322945337726603507008695053350834357829960216733011743927 : Int) * (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) = (690638057898430596787042636688926012518737267581663548123761325301850080268101189894545102920468814278468586560823639388821 : Int) * 5700406321350132644011321 * 174223685404679932001169070871447518862133326470762566276085894015340971395078609616164732737637727365 := rfl
  have hBridge23 : ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH1) = N3.frac (690638057898430596787042636688926012518737267581663548123761325301850080268101189894545102920468814278468586560823639388821) (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 + (690638057898430596787042636688926012518737267581663548123761325301850080268101189894545102920468814278468586560823639388821 : Int) * 1) * (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) = (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876 : Int) * 1 * 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH1)) = N3.frac (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876) (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876 : Int) * 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 = (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876 : Int) * 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P05LogY ^ 2) * q11EdgeS000G038082P05LogH1)) = q11EdgeS000G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 0 5 q11EdgeS000G038082P05LogH1 q11EdgeS000G038082P05LogH0 q11EdgeS000G038082P05LogH1_exact hBridge32
theorem q11EdgeS000G038082P05LogP0_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P05LogP0 := by
  have hBridge1 : q11EdgeS000G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P05LogP1_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P05LogP1 := by
  have hBridge1 : q11EdgeS000G038082P05LogP1 = N3.frac (35543227141222733536569) (5700406321350132644011321) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35543227141222733536569 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 1 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP0 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35543227141222733536569 : Int) * 5700406321350132644011321 = (35543227141222733536569 : Int) * 5700406321350132644011321 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP0 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 0 q11EdgeS000G038082P05LogP0 q11EdgeS000G038082P05LogP1 q11EdgeS000G038082P05LogP0_exact hBridge19
theorem q11EdgeS000G038082P05LogP2_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P05LogP2 := by
  have hBridge1 : q11EdgeS000G038082P05LogP2 = N3.frac (1263320995612552371245430003866770534060291761) (32494632228488551715343746916322440439325576165041) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP1 = N3.frac (35543227141222733536569) (5700406321350132644011321) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32494632228488551715343746916322440439325576165041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35543227141222733536569 : Int) * (35543227141222733536569 : Int) * (32494632228488551715343746916322440439325576165041 : Int) = (1263320995612552371245430003866770534060291761 : Int) * 5700406321350132644011321 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP1 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (1263320995612552371245430003866770534060291761) (32494632228488551715343746916322440439325576165041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32494632228488551715343746916322440439325576165041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32494632228488551715343746916322440439325576165041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1263320995612552371245430003866770534060291761 : Int) * 32494632228488551715343746916322440439325576165041 = (1263320995612552371245430003866770534060291761 : Int) * 32494632228488551715343746916322440439325576165041 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP1 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 1 q11EdgeS000G038082P05LogP1 q11EdgeS000G038082P05LogP2 q11EdgeS000G038082P05LogP1_exact hBridge19
theorem q11EdgeS000G038082P05LogP3_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P05LogP3 := by
  have hBridge1 : q11EdgeS000G038082P05LogP3 = N3.frac (44902505099332597315109129607789355042071216196105934955999502908009) (185232606965223887972617068076911457925125760734559927531863790546168429161) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP2 = N3.frac (1263320995612552371245430003866770534060291761) (32494632228488551715343746916322440439325576165041) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (32494632228488551715343746916322440439325576165041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185232606965223887972617068076911457925125760734559927531863790546168429161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1263320995612552371245430003866770534060291761 : Int) * (35543227141222733536569 : Int) * (185232606965223887972617068076911457925125760734559927531863790546168429161 : Int) = (44902505099332597315109129607789355042071216196105934955999502908009 : Int) * 32494632228488551715343746916322440439325576165041 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP2 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (44902505099332597315109129607789355042071216196105934955999502908009) (185232606965223887972617068076911457925125760734559927531863790546168429161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185232606965223887972617068076911457925125760734559927531863790546168429161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185232606965223887972617068076911457925125760734559927531863790546168429161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44902505099332597315109129607789355042071216196105934955999502908009 : Int) * 185232606965223887972617068076911457925125760734559927531863790546168429161 = (44902505099332597315109129607789355042071216196105934955999502908009 : Int) * 185232606965223887972617068076911457925125760734559927531863790546168429161 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP2 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 2 q11EdgeS000G038082P05LogP2 q11EdgeS000G038082P05LogP3 q11EdgeS000G038082P05LogP2_exact hBridge19
theorem q11EdgeS000G038082P05LogP4_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P05LogP4 := by
  have hBridge1 : q11EdgeS000G038082P05LogP4 = N3.frac (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121) (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP3 = N3.frac (44902505099332597315109129607789355042071216196105934955999502908009) (185232606965223887972617068076911457925125760734559927531863790546168429161) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (185232606965223887972617068076911457925125760734559927531863790546168429161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (44902505099332597315109129607789355042071216196105934955999502908009 : Int) * (35543227141222733536569 : Int) * (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 : Int) = (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121 : Int) * 185232606965223887972617068076911457925125760734559927531863790546168429161 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP3 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121) (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121 : Int) * 1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 = (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121 : Int) * 1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP3 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 3 q11EdgeS000G038082P05LogP3 q11EdgeS000G038082P05LogP4 q11EdgeS000G038082P05LogP3_exact hBridge19
theorem q11EdgeS000G038082P05LogP5_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P05LogP5 := by
  have hBridge1 : q11EdgeS000G038082P05LogP5 = N3.frac (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849) (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP4 = N3.frac (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121) (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1595979937955490567637992450894043899677953159294823339605379838881373965759175844444481121 : Int) * (35543227141222733536569 : Int) * (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 : Int) = (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849 : Int) * 1055901123664726860613145884069378902194747433156136765309611478880854372091385512825240804470531681 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP4 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849) (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849 : Int) * 6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 = (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849 : Int) * 6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP4 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 4 q11EdgeS000G038082P05LogP4 q11EdgeS000G038082P05LogP5 q11EdgeS000G038082P05LogP4_exact hBridge19
theorem q11EdgeS000G038082P05LogP6_exact : (q11EdgeS000G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P05LogP6 := by
  have hBridge1 : q11EdgeS000G038082P05LogP6 = N3.frac (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081) (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921) := rfl
  have hBridge2 : q11EdgeS000G038082P05LogP5 = N3.frac (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849) (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601) := rfl
  have hBridge3 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hInt4 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge8 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge10 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge9.trans hBridge8
  have hInt11 : (6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56726277447586566649514189152811622209793860354447672092391059535507047795514963380306061394385181352254483613849 : Int) * (35543227141222733536569 : Int) * (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 : Int) = (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081 : Int) * 6019065440059117133220918375109529298950909579978580757146320962420802638583593780788556021726187900799804429701705453160601 * 5700406321350132644011321 := rfl
  have hBridge15 : (q11EdgeS000G038082P05LogP5 * (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081) (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081 : Int) * 34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 = (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081 : Int) * 34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 := rfl
  have hBridge19 : (q11EdgeS000G038082P05LogP5 * (q11EdgeS000G038082P05LogY ^ 2)) = q11EdgeS000G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05LogY ^ 2) 5 q11EdgeS000G038082P05LogP5 q11EdgeS000G038082P05LogP6 q11EdgeS000G038082P05LogP5_exact hBridge19
def q11EdgeS000G038082P05LogPositive : QI := ⟨((468063932685 : Rat) / 549755813888), ((936127865371 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P05LogPositive_exact : logPos q11EdgeS000G038082P05LogArgument q11EdgeS000G038082P05LogK = q11EdgeS000G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P05LogArgument q11EdgeS000G038082P05LogK q11EdgeS000G038082P05LogDown q11EdgeS000G038082P05LogUp q11EdgeS000G038082P05LogY q11EdgeS000G038082P05LogH0 q11EdgeS000G038082P05LogP6 q11EdgeS000G038082P05LogPositive
    q11EdgeS000G038082P05LogDown_exact q11EdgeS000G038082P05LogUp_exact q11EdgeS000G038082P05LogY_exact q11EdgeS000G038082P05LogH0_exact q11EdgeS000G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05LogDown = N3.frac (1288040742613) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P05LogUp = N3.frac (644020371307) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P05LogY = N3.frac (188529114837) (2387552370389) := rfl
  have hBridge7 : q11EdgeS000G038082P05LogH0 = N3.frac (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876) (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055) := rfl
  have hBridge8 : q11EdgeS000G038082P05LogP6 = N3.frac (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081) (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288040742613 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288040742612 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387552370389 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387552370388 rfl
  have hInt15 : (0 : Int) * 2387552370389 ≤ (188529114837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188529114837 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G038082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188529114837 : Int) * (331739237261149872923937553267713037454818764166403605191171414258445995202365759133265126297860803358267712220154623563221876 : Int) * (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) = (62542504757546113751144979946225475842681608988550325860377164897282264226669565257712022582576708063771928770542799251647163190114574212 : Int) * 2387552370389 * 331048599203251442327150510631024111442300026898821941643047652933144145122097657943370581194940334543989243633593799923833055 := rfl
  have hBridge21 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0) = N3.frac (62542504757546113751144979946225475842681608988550325860377164897282264226669565257712022582576708063771928770542799251647163190114574212) (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (62542504757546113751144979946225475842681608988550325860377164897282264226669565257712022582576708063771928770542799251647163190114574212 : Int) * (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) = (125085009515092227502289959892450951685363217977100651720754329794564528453339130515424045165153416127543857541085598503294326380229148424 : Int) * 1 * 790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) = N3.frac (125085009515092227502289959892450951685363217977100651720754329794564528453339130515424045165153416127543857541085598503294326380229148424) (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (81919592742612759104010023011606594605993831068603793929525766557008815015869681521554688609908614984706542300459472675843038509856697712243495477615295081535269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188529114837 : Int) * (2016234964195589905076313424884444571443135683950001712163751216741968459208032179674635069169977778827657294444691611172308447516344081 : Int) * (81919592742612759104010023011606594605993831068603793929525766557008815015869681521554688609908614984706542300459472675843038509856697712243495477615295081535269 : Int) = (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 2387552370389 * 34311118683133109216896986232906659534924940938371120171282107127300447589072070242968389122871433230974344983105209322556184216131913392194275163921 := rfl
  have hBridge31 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) = N3.frac (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797) (81919592742612759104010023011606594605993831068603793929525766557008815015869681521554688609908614984706542300459472675843038509856697712243495477615295081535269) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387552370389 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188529114837 : Int) * (188529114837 : Int) * (5700406321350132644011321 : Int) = (35543227141222733536569 : Int) * 2387552370389 * 2387552370389 := rfl
  have hBridge36 : (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) = N3.frac (35543227141222733536569) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G038082P05LogY ^ 2) = (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogY) := pow_two q11EdgeS000G038082P05LogY
  have hBridge38 : (q11EdgeS000G038082P05LogY ^ 2) = N3.frac (35543227141222733536569) (5700406321350132644011321) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5700406321350132644011321 - (35543227141222733536569 : Int) * 1) * (5700406321350132644011321 : Int) = (5664863094208909910474752 : Int) * 1 * 5700406321350132644011321 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2)) = N3.frac (5664863094208909910474752) (5700406321350132644011321) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (81919592742612759104010023011606594605993831068603793929525766557008815015869681521554688609908614984706542300459472675843038509856697712243495477615295081535269 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5700406321350132644011321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81408806927001369829659223026156496801438819126734087172777081006915746318668872205428505233019484585329093234775434406143149334549192850058318586482920236515328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5664863094208909910474752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 5700406321350132644011321 * (81408806927001369829659223026156496801438819126734087172777081006915746318668872205428505233019484585329093234775434406143149334549192850058318586482920236515328 : Int) = (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 81919592742612759104010023011606594605993831068603793929525766557008815015869681521554688609908614984706542300459472675843038509856697712243495477615295081535269 * (5664863094208909910474752 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))) = N3.frac (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797) (81408806927001369829659223026156496801438819126734087172777081006915746318668872205428505233019484585329093234775434406143149334549192850058318586482920236515328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81408806927001369829659223026156496801438819126734087172777081006915746318668872205428505233019484585329093234775434406143149334549192850058318586482920236515328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * (40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 : Int) = (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 1 * 81408806927001369829659223026156496801438819126734087172777081006915746318668872205428505233019484585329093234775434406143149334549192850058318586482920236515328 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2)))) = N3.frac (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797) (40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G038082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G038082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G038082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644020371307 : Int) * 1099511627776 - (1288040742613 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288040742613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288040742613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288040742613 : Int) = (1 : Int) * 1099511627776 * (1288040742613 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) / q11EdgeS000G038082P05LogDown) = N3.frac (1) (1288040742613) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((125085009515092227502289959892450951685363217977100651720754329794564528453339130515424045165153416127543857541085598503294326380229148424 : Int) * 40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 - (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395) * (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) = (354294727020387240317132130531608925494635871836886084698042804150880172250020106137266353124312828935273324740425469467367908616677841821170783864013046273656589 : Int) * 790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 * 40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) = N3.frac (354294727020387240317132130531608925494635871836886084698042804150880172250020106137266353124312828935273324740425469467367908616677841821170783864013046273656589) (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G038082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((354294727020387240317132130531608925494635871836886084698042804150880172250020106137266353124312828935273324740425469467367908616677841821170783864013046273656589 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) * (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Int) = (181777244983757565126458758259700450084675116038429478312397997565207058558848972365720964650969712138354981545155079972523055299160916727476621478070799291624031980409576355709 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogK : Rat) * L2.lo)) = N3.frac (181777244983757565126458758259700450084675116038429478312397997565207058558848972365720964650969712138354981545155079972523055299160916727476621478070799291624031980409576355709) (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((125085009515092227502289959892450951685363217977100651720754329794564528453339130515424045165153416127543857541085598503294326380229148424 : Int) * 40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 + (380118993103204952543090222928644224064564178174782410558866472889845048643463048874670692251614178937337589296043986907754691496194020681254229797 : Int) * 790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395) * (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) = (354294727020429053406373483076388665419158022701533186757642030216041647562037989092617134059689042711421002300108576602190473455237694837235365206287984238934259 : Int) * 790395867741680997924171328069073361436675926824400787441501853082611292228881275046639745860228383833926178029506104398921418119961408395 * 40704403463500684914829611513078248400719409563367043586388540503457873159334436102714252616509742292664546617387717203071574667274596425029159293241460118257664 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) = N3.frac (354294727020429053406373483076388665419158022701533186757642030216041647562037989092617134059689042711421002300108576602190473455237694837235365206287984238934259) (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288040742613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((354294727020429053406373483076388665419158022701533186757642030216041647562037989092617134059689042711421002300108576602190473455237694837235365206287984238934259 : Int) * 1288040742613 + (1 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) * (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) = (354294727022167152300629642442608932807040291842727585826140610960672891323759953783255646199460997186000679635485292393506954705247668202226943345853360162093299 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 * 1288040742613 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) / q11EdgeS000G038082P05LogDown)) = N3.frac (354294727022167152300629642442608932807040291842727585826140610960672891323759953783255646199460997186000679635485292393506954705247668202226943345853360162093299) (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G038082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((354294727022167152300629642442608932807040291842727585826140610960672891323759953783255646199460997186000679635485292393506954705247668202226943345853360162093299 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520) * (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Int) = (181777244983927310761084789572785295149097728098886784677424221161377284319403402123190091933962224100900055892552680027477164124131748677399669124454124552912990888598232238211 : Int) * 2238742190492537670315628633219303662039567525985187397251369727690183023763393985649283893908035826096550063956324446168936606700102803376603761128280306504171520 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) / q11EdgeS000G038082P05LogDown)) + ((q11EdgeS000G038082P05LogK : Rat) * L2.hi)) = N3.frac (181777244983927310761084789572785295149097728098886784677424221161377284319403402123190091933962224100900055892552680027477164124131748677399669124454124552912990888598232238211) (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936127865370 : Int) * 213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 ≤ (181777244983757565126458758259700450084675116038429478312397997565207058558848972365720964650969712138354981545155079972523055299160916727476621478070799291624031980409576355709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7132681170467972123222081587198330188871003532614758947607690774628120248618148085648096006728742987208185241048163648324529255286695728349862832343307140414242044164580573184 rfl
  have hInt114 : (181777244983757565126458758259700450084675116038429478312397997565207058558848972365720964650969712138354981545155079972523055299160916727476621478070799291624031980409576355709 : Int) * 1099511627776 < ((936127865370 : Int)+1) * 213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 206370411642312185949786325358917512824851180265716253516092577750512930449032187764999248001529678538418003414454579707325095254534509732828321784535231611585757955835419426815 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogK : Rat) * L2.lo))) = N3.frac (936127865370) 1099511627776 := root129_rdn_cert (936127865370 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936127865371 : Int)-1) * 213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 < (181777244983927310761084789572785295149097728098886784677424221161377284319403402123190091933962224100900055892552680027477164124131748677399669124454124552912990888598232238211 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193769980206005810195886766367264102364053247894923502098873096347236795130951181074877124363815782465284331139467410771450642236124931342085460135827036179299007111456396148735 rfl
  have hInt118 : (181777244983927310761084789572785295149097728098886784677424221161377284319403402123190091933962224100900055892552680027477164124131748677399669124454124552912990888598232238211 : Int) * 1099511627776 ≤ (936127865371 : Int) * 213503092812780158073008406946115843013722183798331012463700268525141050697650335850647344008258421525626188655502743355649624509821205461178184616878538752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19733112606774347877121640578851740649668935903407510364827172177904255566699154775770219644442639060341857516035332584198982273696274119092724481051502572700992888543603851264 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) / q11EdgeS000G038082P05LogDown)) + ((q11EdgeS000G038082P05LogK : Rat) * L2.hi))) = N3.frac (936127865371) 1099511627776 := root129_rup_cert (936127865371 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G038082P05LogPositive.lo = N3.frac (468063932685) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G038082P05LogPositive.hi = N3.frac (936127865371) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936127865370 : Int) * 549755813888 = (468063932685 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogK : Rat) * L2.lo))) = q11EdgeS000G038082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936127865371 : Int) * 1099511627776 = (936127865371 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G038082P05LogY * q11EdgeS000G038082P05LogP6) / ((1 : Rat) - (q11EdgeS000G038082P05LogY ^ 2))))) + ((q11EdgeS000G038082P05LogUp - q11EdgeS000G038082P05LogDown) / q11EdgeS000G038082P05LogDown)) + ((q11EdgeS000G038082P05LogK : Rat) * L2.hi))) = q11EdgeS000G038082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G038082P05LogValue : QI := ⟨((468063932685 : Rat) / 549755813888), ((936127865371 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G038082P05LogValue_exact : logI q11EdgeS000G038082P05LogArgument = q11EdgeS000G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P05LogArgument q11EdgeS000G038082P05LogK q11EdgeS000G038082P05LogPositive q11EdgeS000G038082P05LogValue q11EdgeS000G038082P05LogK_exact q11EdgeS000G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05LogArgument = N3.frac (57300355308451354092823078640409884884889) (24456682484094894851491657823710506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24456682484094894851491657823710506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24456682484094894851491657823710506249999 rfl
  have hInt7 : (0 : Int) * 24456682484094894851491657823710506250000 < (57300355308451354092823078640409884884889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57300355308451354092823078640409884884888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P05LogPositive.lo = N3.frac (468063932685) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G038082P05LogPositive.hi = N3.frac (936127865371) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G038082P05LogValue.lo = N3.frac (468063932685) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G038082P05LogValue.hi = N3.frac (936127865371) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468063932685 : Int) * 549755813888 = (468063932685 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G038082P05LogPositive.lo = q11EdgeS000G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (936127865371 : Int) * 1099511627776 = (936127865371 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G038082P05LogPositive.hi = q11EdgeS000G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P05AtanMagnitude : Rat := ((18395499241845043609 : Rat) / 812997231250000000)
def q11EdgeS000G038082P05AtanReduced : Rat := ((812997231250000000 : Rat) / 18395499241845043609)
def q11EdgeS000G038082P05AtanRatio : Rat := ((812997231250000000 : Rat) / 18395499241845043609)
def q11EdgeS000G038082P05AtanDown : Rat := ((48593403057 : Rat) / 1099511627776)
def q11EdgeS000G038082P05AtanUp : Rat := ((24296701529 : Rat) / 549755813888)
def q11EdgeS000G038082P05AtanIndex : Nat := 0
theorem q11EdgeS000G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P05AtanArgument = q11EdgeS000G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P05AtanArgument = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (812997231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812997231249999999 rfl
  have hInt5 : (0 : Int) * 812997231250000000 ≤ (18395499241845043609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18395499241845043609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P05AtanMagnitude = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hInt8 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18395499241845043609 : Int) * 812997231250000000 = (18395499241845043609 : Int) * 812997231250000000 := rfl
  have hBridge11 : q11EdgeS000G038082P05AtanArgument = q11EdgeS000G038082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P05AtanMagnitude = q11EdgeS000G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P05AtanMagnitude = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (812997231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812997231249999999 rfl
  have hInt5 : (1 : Int) * 812997231250000000 < (18395499241845043609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17582502010595043608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (812997231250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 812997231250000000 * (18395499241845043609 : Int) = (812997231250000000 : Int) * 1 * (18395499241845043609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P05AtanMagnitude) = N3.frac (812997231250000000) (18395499241845043609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P05AtanReduced = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hInt14 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (812997231250000000 : Int) * 18395499241845043609 = (812997231250000000 : Int) * 18395499241845043609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P05AtanMagnitude) = q11EdgeS000G038082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P05AtanIndex_exact : atIdx q11EdgeS000G038082P05AtanReduced = q11EdgeS000G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P05AtanReduced = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (18395499241845043609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18395499241845043608 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (812997231250000000 : Int) * 8 < (1 : Int) * 18395499241845043609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11891521391845043608 rfl
  have hBridge13 : q11EdgeS000G038082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P05AtanIndex]
theorem q11EdgeS000G038082P05AtanRatio_exact : (q11EdgeS000G038082P05AtanReduced - (q11EdgeS000G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P05AtanReduced * ((q11EdgeS000G038082P05AtanIndex : Rat) / 4)) = q11EdgeS000G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P05AtanReduced = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((812997231250000000 : Int) * 1 - (0 : Int) * 18395499241845043609) * (18395499241845043609 : Int) = (812997231250000000 : Int) * 18395499241845043609 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P05AtanReduced - ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (812997231250000000) (18395499241845043609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (812997231250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 18395499241845043609 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P05AtanReduced * ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P05AtanReduced * ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (812997231250000000 : Int) * 1 * (18395499241845043609 : Int) = (812997231250000000 : Int) * 18395499241845043609 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P05AtanReduced - ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P05AtanReduced * ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (812997231250000000) (18395499241845043609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P05AtanRatio = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hInt35 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (18395499241845043609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (812997231250000000 : Int) * 18395499241845043609 = (812997231250000000 : Int) * 18395499241845043609 := rfl
  have hBridge38 : ((q11EdgeS000G038082P05AtanReduced - ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P05AtanReduced * ((q11EdgeS000G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P05AtanDown_exact : rdn q11EdgeS000G038082P05AtanRatio = q11EdgeS000G038082P05AtanDown := by
  have hBridge1 : q11EdgeS000G038082P05AtanRatio = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hInt2 : 0 < (18395499241845043609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (48593403057 : Int) * 18395499241845043609 ≤ (812997231250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15354470770121087287 rfl
  have hInt4 : (812997231250000000 : Int) * 1099511627776 < ((48593403057 : Int)+1) * 18395499241845043609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041028471723956321 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P05AtanRatio) = N3.frac (48593403057) 1099511627776 := root129_rdn_cert (48593403057 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48593403057 : Int) * 1099511627776 = (48593403057 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P05AtanRatio) = q11EdgeS000G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P05AtanUp_exact : rup q11EdgeS000G038082P05AtanRatio = q11EdgeS000G038082P05AtanUp := by
  have hBridge1 : q11EdgeS000G038082P05AtanRatio = N3.frac (812997231250000000) (18395499241845043609) := rfl
  have hInt2 : 0 < (18395499241845043609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((48593403058 : Int)-1) * 18395499241845043609 < (812997231250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15354470770121087286 rfl
  have hInt4 : (812997231250000000 : Int) * 1099511627776 ≤ (48593403058 : Int) * 18395499241845043609 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3041028471723956322 rfl
  have hBridge5 : (rup q11EdgeS000G038082P05AtanRatio) = N3.frac (48593403058) 1099511627776 := root129_rup_cert (48593403058 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P05AtanUp = N3.frac (24296701529) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48593403058 : Int) * 549755813888 = (24296701529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P05AtanRatio) = q11EdgeS000G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P05AtanH0 : Rat := ((993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS000G038082P05AtanH1 : Rat := ((821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS000G038082P05AtanH2 : Rat := ((135857702959132609718889646985033546901717641219196276742487411312469791357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS000G038082P05AtanH3 : Rat := ((16052133845272706281235385193299869756303560326471 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G038082P05AtanH4 : Rat := ((13276932146374980409260695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P05AtanP1 : Rat := ((2361318820660056945249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G038082P05AtanP2 : Rat := ((5575826572803402174612021743331441383672001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G038082P05AtanP3 : Rat := ((13166304227097136769823107682386556810646855404601462766631273249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G038082P05AtanP4 : Rat := ((31089841969980533571054044308389754814907650851122908128444740975445896571086351344001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G038082P05AtanP5 : Rat := ((73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G038082P05AtanP6 : Rat := ((173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G038082P05AtanH6_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 6 0 = q11EdgeS000G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P05AtanH5_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 5 1 = q11EdgeS000G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2361318820660056945249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH6)) = q11EdgeS000G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 5 0 q11EdgeS000G038082P05AtanH6 q11EdgeS000G038082P05AtanH5 q11EdgeS000G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d19d50d58ecc6f58 : q11EdgeS000G038082P05AtanH4 = N3.frac (13276932146374980409260695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanH4_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 4 2 = q11EdgeS000G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH4 = N3.frac (13276932146374980409260695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d19d50d58ecc6f58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2361318820660056945249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2361318820660056945249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH5) = N3.frac (-2361318820660056945249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2361318820660056945249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13276932146374980409260695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH5)) = N3.frac (13276932146374980409260695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13276932146374980409260695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13276932146374980409260695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH5)) = q11EdgeS000G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 4 1 q11EdgeS000G038082P05AtanH5 q11EdgeS000G038082P05AtanH4 q11EdgeS000G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3f9b0b1c19b2f2f7 : q11EdgeS000G038082P05AtanH3 = N3.frac (16052133845272706281235385193299869756303560326471) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanH3_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 3 3 = q11EdgeS000G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH3 = N3.frac (16052133845272706281235385193299869756303560326471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f9b0b1c19b2f2f7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH4 = N3.frac (13276932146374980409260695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d19d50d58ecc6f58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2361318820660056945249 : Int) * (13276932146374980409260695 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-3483452195317974143592566654177637130242520895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH4) = N3.frac (-3483452195317974143592566654177637130242520895) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-3483452195317974143592566654177637130242520895 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16052133845272706281235385193299869756303560326471 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH4)) = N3.frac (16052133845272706281235385193299869756303560326471) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16052133845272706281235385193299869756303560326471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16052133845272706281235385193299869756303560326471 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH4)) = q11EdgeS000G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 3 2 q11EdgeS000G038082P05AtanH4 q11EdgeS000G038082P05AtanH3 q11EdgeS000G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_29ffec3a5ed3dc54 : q11EdgeS000G038082P05AtanH2 = N3.frac (135857702959132609718889646985033546901717641219196276742487411312469791357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanH2_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 2 4 = q11EdgeS000G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH2 = N3.frac (135857702959132609718889646985033546901717641219196276742487411312469791357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29ffec3a5ed3dc54
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH3 = N3.frac (16052133845272706281235385193299869756303560326471) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3f9b0b1c19b2f2f7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2361318820660056945249 : Int) * (16052133845272706281235385193299869756303560326471 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-37904205760596731804852114434235763399723768045276606575253237412386279 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH3) = N3.frac (-37904205760596731804852114434235763399723768045276606575253237412386279) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-37904205760596731804852114434235763399723768045276606575253237412386279 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135857702959132609718889646985033546901717641219196276742487411312469791357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH3)) = N3.frac (135857702959132609718889646985033546901717641219196276742487411312469791357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135857702959132609718889646985033546901717641219196276742487411312469791357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135857702959132609718889646985033546901717641219196276742487411312469791357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH3)) = q11EdgeS000G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 2 3 q11EdgeS000G038082P05AtanH3 q11EdgeS000G038082P05AtanH2 q11EdgeS000G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a8e954341f52617f : q11EdgeS000G038082P05AtanH1 = N3.frac (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanH1_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 1 5 = q11EdgeS000G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH1 = N3.frac (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e954341f52617f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH2 = N3.frac (135857702959132609718889646985033546901717641219196276742487411312469791357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_29ffec3a5ed3dc54
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2361318820660056945249 : Int) * (135857702959132609718889646985033546901717641219196276742487411312469791357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-320803350929043342608680131186667601631451782326631228240240280390816484333504055044693802412893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH2) = N3.frac (-320803350929043342608680131186667601631451782326631228240240280390816484333504055044693802412893) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-320803350929043342608680131186667601631451782326631228240240280390816484333504055044693802412893 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH2)) = N3.frac (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH2)) = q11EdgeS000G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 1 4 q11EdgeS000G038082P05AtanH2 q11EdgeS000G038082P05AtanH1 q11EdgeS000G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_efb735b5c874de7c : q11EdgeS000G038082P05AtanH0 = N3.frac (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanH0_exact : hsum (-q11EdgeS000G038082P05AtanDown ^ 2) 0 6 = q11EdgeS000G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge8 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (-2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P05AtanH0 = N3.frac (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efb735b5c874de7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P05AtanH1 = N3.frac (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a8e954341f52617f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2361318820660056945249 : Int) * (821392598776763251694257316481717561317146885760331422744890298170382144972546099593706322063343081 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-646523267547481978169591511109322490498457881243351473421361151847984418116533566875254711102934921416411208241839990723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH1) = N3.frac (-646523267547481978169591511109322490498457881243351473421361151847984418116533566875254711102934921416411208241839990723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-646523267547481978169591511109322490498457881243351473421361151847984418116533566875254711102934921416411208241839990723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH1)) = N3.frac (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P05AtanDown ^ 2)) * q11EdgeS000G038082P05AtanH1)) = q11EdgeS000G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P05AtanDown ^ 2) 0 5 q11EdgeS000G038082P05AtanH1 q11EdgeS000G038082P05AtanH0 q11EdgeS000G038082P05AtanH1_exact hBridge33
theorem q11EdgeS000G038082P05AtanP0_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1363ebe3bf09fa41 : q11EdgeS000G038082P05AtanP1 = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP1_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP1 = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1363ebe3bf09fa41
  have hBridge2 : q11EdgeS000G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP0 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2361318820660056945249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2361318820660056945249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP0 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 0 q11EdgeS000G038082P05AtanP0 q11EdgeS000G038082P05AtanP1 q11EdgeS000G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ac12dfd35d61beac : q11EdgeS000G038082P05AtanP2 = N3.frac (5575826572803402174612021743331441383672001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP2_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP2 = N3.frac (5575826572803402174612021743331441383672001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac12dfd35d61beac
  have hBridge2 : q11EdgeS000G038082P05AtanP1 = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1363ebe3bf09fa41
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2361318820660056945249 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (5575826572803402174612021743331441383672001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP1 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (5575826572803402174612021743331441383672001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5575826572803402174612021743331441383672001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (5575826572803402174612021743331441383672001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP1 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 1 q11EdgeS000G038082P05AtanP1 q11EdgeS000G038082P05AtanP2 q11EdgeS000G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_750f4a10d69f65fd : q11EdgeS000G038082P05AtanP3 = N3.frac (13166304227097136769823107682386556810646855404601462766631273249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP3_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP3 = N3.frac (13166304227097136769823107682386556810646855404601462766631273249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_750f4a10d69f65fd
  have hBridge2 : q11EdgeS000G038082P05AtanP2 = N3.frac (5575826572803402174612021743331441383672001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac12dfd35d61beac
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5575826572803402174612021743331441383672001 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (13166304227097136769823107682386556810646855404601462766631273249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP2 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (13166304227097136769823107682386556810646855404601462766631273249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13166304227097136769823107682386556810646855404601462766631273249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (13166304227097136769823107682386556810646855404601462766631273249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP2 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 2 q11EdgeS000G038082P05AtanP2 q11EdgeS000G038082P05AtanP3 q11EdgeS000G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0d90a1b56e82b643 : q11EdgeS000G038082P05AtanP4 = N3.frac (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP4_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP4 = N3.frac (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d90a1b56e82b643
  have hBridge2 : q11EdgeS000G038082P05AtanP3 = N3.frac (13166304227097136769823107682386556810646855404601462766631273249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_750f4a10d69f65fd
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13166304227097136769823107682386556810646855404601462766631273249 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP3 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP3 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 3 q11EdgeS000G038082P05AtanP3 q11EdgeS000G038082P05AtanP4 q11EdgeS000G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_792d50b4247b3e09 : q11EdgeS000G038082P05AtanP5 = N3.frac (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP5_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP5 = N3.frac (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792d50b4247b3e09
  have hBridge2 : q11EdgeS000G038082P05AtanP4 = N3.frac (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d90a1b56e82b643
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31089841969980533571054044308389754814907650851122908128444740975445896571086351344001 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP4 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP4 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 4 q11EdgeS000G038082P05AtanP4 q11EdgeS000G038082P05AtanP5 q11EdgeS000G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cf7da862a6ba07b8 : q11EdgeS000G038082P05AtanP6 = N3.frac (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanP6_exact : (q11EdgeS000G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P05AtanP6 = N3.frac (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf7da862a6ba07b8
  have hBridge2 : q11EdgeS000G038082P05AtanP5 = N3.frac (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_792d50b4247b3e09
  have hBridge3 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48593403057 : Int) * (48593403057 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2361318820660056945249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P05AtanDown ^ 2) = (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanDown) := pow_two q11EdgeS000G038082P05AtanDown
  have hBridge10 : (q11EdgeS000G038082P05AtanDown ^ 2) = N3.frac (2361318820660056945249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73413028975061975073951225411419637714909888981961574523658385816052060918631548280105116044338445621601249 : Int) * (2361318820660056945249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P05AtanP5 * (q11EdgeS000G038082P05AtanDown ^ 2)) = N3.frac (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P05AtanP5 * (q11EdgeS000G038082P05AtanDown ^ 2)) = q11EdgeS000G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P05AtanDown ^ 2) 5 q11EdgeS000G038082P05AtanP5 q11EdgeS000G038082P05AtanP6 q11EdgeS000G038082P05AtanP5_exact hBridge19
def q11EdgeS000G038082P05AtanSeries : QI := ⟨((758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Rat) / (5005 * 2 ^ 520)), ((758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082P05AtanShifted : QI := ⟨((758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Rat) / (5005 * 2 ^ 520)), ((758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS000G038082P05AtanPositive : QI := ⟨((500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Rat) / (95462799072265625 * 2 ^ 520)), ((500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS000G038082P05AtanValue : QI := ⟨((1678547024241 : Rat) / 1099511627776), ((1678547024243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3fc488a36ff827d4 : q11EdgeS000G038082P05AtanSeries.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b5ecd4baea10743 : q11EdgeS000G038082P05AtanSeries.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanSeries_exact : atser q11EdgeS000G038082P05AtanRatio = q11EdgeS000G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P05AtanRatio q11EdgeS000G038082P05AtanDown q11EdgeS000G038082P05AtanUp q11EdgeS000G038082P05AtanH0 q11EdgeS000G038082P05AtanP6 q11EdgeS000G038082P05AtanSeries
    q11EdgeS000G038082P05AtanDown_exact q11EdgeS000G038082P05AtanUp_exact q11EdgeS000G038082P05AtanH0_exact q11EdgeS000G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05AtanDown = N3.frac (48593403057) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G038082P05AtanUp = N3.frac (24296701529) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G038082P05AtanH0 = N3.frac (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_efb735b5c874de7c
  have hBridge7 : q11EdgeS000G038082P05AtanP6 = N3.frac (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cf7da862a6ba07b8
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (48593403057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48593403057 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (48593403057 : Int) * (993519679795912325039359289710050249126438272358007700966382491116301350058367326365538206301750130181406310001265944959037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (48278502245384347111671579353917704419524277123523410014569352798042153366459493965440060973553761440407297348974606243642462295576109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) = N3.frac (48278502245384347111671579353917704419524277123523410014569352798042153366459493965440060973553761440407297348974606243642462295576109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48593403057 : Int) * (173351567000475932055247652993816260171280384767770198502282361022249005968716756958653638600905768792676320657289199382903016001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) = N3.frac (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat)) = N3.frac (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((48278502245384347111671579353917704419524277123523410014569352798042153366459493965440060973553761440407297348974606243642462295576109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) - ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat))) = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((48278502245384347111671579353917704419524277123523410014569352798042153366459493965440060973553761440407297348974606243642462295576109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8423742565816667477188395593881786259103403592778300598974304503575732491655452103961765744593427588218972719439429230626241931277513315057 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (758746662657983831550693919054739679164759145891035325630802571203087043984534637909235332679514513925561564581904681704656504282098944816625779918823990836337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) + ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat))) = N3.frac (758746662657983831550693919054739679164759145891035325630802571203087043984534637909235332679514513925561564581904681704656504282098944816625779918823990836337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24296701529 : Int) * 1099511627776 - (48593403057 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G038082P05AtanUp - q11EdgeS000G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((758746662657983831550693919054739679164759145891035325630802571203087043984534637909235332679514513925561564581904681704656504282098944816625779918823990836337 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) + ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P05AtanUp - q11EdgeS000G038082P05AtanDown)) = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P05AtanSeries.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fc488a36ff827d4
  have hBridge52 : q11EdgeS000G038082P05AtanSeries.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b5ecd4baea10743
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) - ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat))) = q11EdgeS000G038082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanH0) + ((q11EdgeS000G038082P05AtanDown * q11EdgeS000G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P05AtanUp - q11EdgeS000G038082P05AtanDown)) = q11EdgeS000G038082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_967c89882fd70314 : q11EdgeS000G038082P05AtanShifted.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_418324a1c9c74b0b : q11EdgeS000G038082P05AtanShifted.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanShifted_exact : atanS q11EdgeS000G038082P05AtanReduced = q11EdgeS000G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P05AtanReduced q11EdgeS000G038082P05AtanRatio q11EdgeS000G038082P05AtanIndex q11EdgeS000G038082P05AtanSeries q11EdgeS000G038082P05AtanShifted
    q11EdgeS000G038082P05AtanIndex_exact q11EdgeS000G038082P05AtanRatio_exact q11EdgeS000G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05AtanSeries.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fc488a36ff827d4
  have hBridge5 : q11EdgeS000G038082P05AtanSeries.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8b5ecd4baea10743
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P05AtanSeries.lo) = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P05AtanSeries.hi) = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P05AtanShifted.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967c89882fd70314
  have hBridge17 : q11EdgeS000G038082P05AtanShifted.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418324a1c9c74b0b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P05AtanSeries.lo) = q11EdgeS000G038082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P05AtanSeries.hi) = q11EdgeS000G038082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_519a8c35434c0707 : q11EdgeS000G038082P05AtanPositive.lo = N3.frac (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_03dfd64d3f910c38 : q11EdgeS000G038082P05AtanPositive.hi = N3.frac (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P05AtanPositive_exact : atanP q11EdgeS000G038082P05AtanMagnitude = q11EdgeS000G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P05AtanMagnitude q11EdgeS000G038082P05AtanReduced q11EdgeS000G038082P05AtanShifted q11EdgeS000G038082P05AtanPositive
    q11EdgeS000G038082P05AtanReduced_exact q11EdgeS000G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05AtanMagnitude = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (812997231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812997231249999999 rfl
  have hInt7 : (1 : Int) * 812997231250000000 < (18395499241845043609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17582502010595043608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P05AtanShifted.lo = N3.frac (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967c89882fd70314
  have hBridge24 : q11EdgeS000G038082P05AtanShifted.hi = N3.frac (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_418324a1c9c74b0b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (758746662673608183045025460172804573299873943251307059334840751813137124567459623462028259608216645971394341897559615494919144429690661934900617786781973167217 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P05AtanShifted.hi) = N3.frac (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (758746662657983825064412143375905721729694538602059906121181804763795582774320170155921314104816393875001941244965438776047510313738437234419492835138738242447 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P05AtanShifted.lo) = N3.frac (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P05AtanPositive.lo = N3.frac (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519a8c35434c0707
  have hBridge46 : q11EdgeS000G038082P05AtanPositive.hi = N3.frac (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03dfd64d3f910c38
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P05AtanShifted.hi) = q11EdgeS000G038082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P05AtanShifted.lo) = q11EdgeS000G038082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P05AtanValue_exact : atanI q11EdgeS000G038082P05AtanArgument = q11EdgeS000G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P05AtanArgument q11EdgeS000G038082P05AtanMagnitude q11EdgeS000G038082P05AtanPositive q11EdgeS000G038082P05AtanValue
    q11EdgeS000G038082P05AtanMagnitude_exact q11EdgeS000G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05AtanArgument = N3.frac (18395499241845043609) (812997231250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (812997231250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 812997231249999999 rfl
  have hInt7 : (0 : Int) * 812997231250000000 ≤ (18395499241845043609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18395499241845043609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P05AtanPositive.lo = N3.frac (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_519a8c35434c0707
  have hBridge10 : q11EdgeS000G038082P05AtanPositive.hi = N3.frac (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_03dfd64d3f910c38
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1678547024241 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20499269960463492118912068211181843690135491586658709544983502643319050400723877811539911803116044197955166191021212587929484087793964062755124239553427448901416527748661248 rfl
  have hInt13 : (500225233202106617060826887295554774314103664681653075090246890689876191731678942764491953459166677222744385015481761347005065914645352807197331085165752152754540828981499923 : Int) * 1099511627776 < ((1678547024241 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 307167129889940309069408220441260831446750377222252075882293963303103942619384045132275424438706961932848590890147550520093163292449163781883061372143110151098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P05AtanPositive.lo) = N3.frac (1678547024241) 1099511627776 := root129_rdn_cert (1678547024241 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1678547024243 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20499407789016559738187814917127575220496417632487531510000587136098496452483651932056773681572086917041137256031634392943002465517347492621990312848449727319828135344603135 rfl
  have hInt17 : (500225233202404628040794178126534752982867596688446156103826121117472944865990383753779636079895425991523680520173278735120472985038688701527748981941754835067979864950138861 : Int) * 1099511627776 ≤ (1678547024243 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 307166992061387241450132473735315099916389451176423253917276878810324496567624271011758562560250919213762619825137128715079644914725780352016195298848087872680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS000G038082P05AtanPositive.hi) = N3.frac (1678547024243) 1099511627776 := root129_rup_cert (1678547024243 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P05AtanValue.lo = N3.frac (1678547024241) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G038082P05AtanValue.hi = N3.frac (1678547024243) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1678547024241 : Int) * 1099511627776 = (1678547024241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P05AtanPositive.lo) = q11EdgeS000G038082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1678547024243 : Int) * 1099511627776 = (1678547024243 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P05AtanPositive.hi) = q11EdgeS000G038082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P05 : EV := ⟨⟨((-213037872899 : Rat) / 274877906944), ((-426075745797 : Rat) / 549755813888)⟩, ⟨((468063932685 : Rat) / 1099511627776), ((936127865371 : Rat) / 2199023255552)⟩, ⟨((1678547024241 : Rat) / 1099511627776), ((1678547024243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G038082P05AtU_exact : edge q11EdgeS000G038082P05U q11EdgeS000G038082Y = q11EdgeS000G038082P05 := by
  refine q11Edge082_exact q11EdgeS000G038082P05U q11EdgeS000G038082Y q11EdgeS000G038082P05LogArgument q11EdgeS000G038082P05AtanArgument q11EdgeS000G038082P05LogValue q11EdgeS000G038082P05AtanValue q11EdgeS000G038082P05
    q11EdgeS000G038082P05LogArgument_exact q11EdgeS000G038082P05AtanArgument_exact q11EdgeS000G038082P05LogValue_exact q11EdgeS000G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P05U = N3.frac (239141490143985566917) (156386324479140102500) := rfl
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
  have hInt17 : 0 < (156386324479140102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156386324479140102499 rfl
  have hInt18 : (0 : Int) * 156386324479140102500 ≤ (239141490143985566917 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239141490143985566917 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P05LogValue.lo = N3.frac (468063932685) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G038082P05LogValue.hi = N3.frac (936127865371) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468063932685 : Int) * (1099511627776 : Int) = (468063932685 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) = N3.frac (468063932685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (936127865371 : Int) * (2199023255552 : Int) = (936127865371 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) = N3.frac (936127865371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P05AtanValue.lo = N3.frac (1678547024241) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G038082P05AtanValue.hi = N3.frac (1678547024243) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468063932685 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631447695091 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631447695091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (239141490143985566917 : Int) * (-631447695091 : Int) * (171948582189965049456534487040000 : Int) = (-151005342752046779946110592904447 : Int) * 156386324479140102500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (-151005342752046779946110592904447) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (1678547024241 : Int) * (2149357277374563118206681088 : Int) = (221756288525014690318828125 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.lo) = N3.frac (221756288525014690318828125) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-151005342752046779946110592904447 : Int) * 2149357277374563118206681088 + (221756288525014690318828125 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-133264839670045604720604342904447 : Int) * 171948582189965049456534487040000 * 2149357277374563118206681088 := rfl
  have hBridge57 : ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.lo)) = N3.frac (-133264839670045604720604342904447) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((936127865371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1262895390181 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1262895390181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156386324479140102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (239141490143985566917 : Int) * (-1262895390181 : Int) * (343897164379930098913068974080000 : Int) = (-302010685503854418402077200241977 : Int) * 156386324479140102500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302010685503854418402077200241977) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (1678547024243 : Int) * (2149357277374563118206681088 : Int) = (221756288525278914418984375 : Int) * 62554529791656041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.hi) = N3.frac (221756288525278914418984375) (2149357277374563118206681088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149357277374563118206681088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (343897164379930098913068974080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302010685503854418402077200241977 : Int) * 2149357277374563118206681088 + (221756288525278914418984375 : Int) * 343897164379930098913068974080000) * (343897164379930098913068974080000 : Int) = (-266529679339809792095039700241977 : Int) * 343897164379930098913068974080000 * 2149357277374563118206681088 := rfl
  have hBridge77 : ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.hi)) = N3.frac (-266529679339809792095039700241977) (343897164379930098913068974080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-852151491596 : Int) * 171948582189965049456534487040000 ≤ (-133264839670045604720604342904447 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76615522987821546827334316720128 rfl
  have hInt80 : (-133264839670045604720604342904447 : Int) * 1099511627776 < ((-852151491596 : Int)+1) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 95333059202143502629200170319871 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.lo))) = N3.frac (-852151491596) 1099511627776 := root129_rdn_cert (-852151491596 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (343897164379930098913068974080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-852151491594 : Int)-1) * 343897164379930098913068974080000 < (-266529679339809792095039700241977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118755525966376392989160503246847 rfl
  have hInt84 : (-266529679339809792095039700241977 : Int) * 1099511627776 ≤ (-852151491594 : Int) * 343897164379930098913068974080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 225141638413553705923908470833152 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.hi))) = N3.frac (-852151491594) 1099511627776 := root129_rup_cert (-852151491594 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P05.g.lo = N3.frac (-213037872899) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-852151491596 : Int) * 274877906944 = (-213037872899 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.lo))) = q11EdgeS000G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P05.g.hi = N3.frac (-426075745797) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-852151491594 : Int) * 549755813888 = (-426075745797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P05AtanValue.hi))) = q11EdgeS000G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P05.l.lo = N3.frac (468063932685) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468063932685 : Int) * 1099511627776 = (468063932685 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.lo) = q11EdgeS000G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P05.l.hi = N3.frac (936127865371) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (936127865371 : Int) * 2199023255552 = (936127865371 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P05LogValue.hi) = q11EdgeS000G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P05.a.lo = N3.frac (1678547024241) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1678547024241 : Int) * 1099511627776 = (1678547024241 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G038082P05AtanValue.lo = q11EdgeS000G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P05.a.hi = N3.frac (1678547024243) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1678547024243 : Int) * 1099511627776 = (1678547024243 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G038082P05AtanValue.hi = q11EdgeS000G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P05_exact : edge (q11EdgeS000G038082X - pinnedEdge 5) q11EdgeS000G038082Y = q11EdgeS000G038082P05 := by
  rw [q11EdgeS000G038082P05U_exact]
  exact q11EdgeS000G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
