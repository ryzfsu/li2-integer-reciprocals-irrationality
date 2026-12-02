/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G007.Coordinates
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
def q11EdgeS003G007082P07U : Rat := ((793204325586926628427 : Rat) / 631015271653915755625)
def q11EdgeS003G007082P07LogArgument : Rat := ((648888530929998364392075623206685724494329 : Rat) / 398180273060465096921364114204614719140625)
def q11EdgeS003G007082P07AtanArgument : Rat := ((793204325586926628427 : Rat) / 140411640543750000000)
theorem q11EdgeS003G007082P07U_exact : q11EdgeS003G007082X - pinnedEdge 7 = q11EdgeS003G007082P07U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (36 : Int) * 5048122173231326045000) * (631015271653915755625 : Int) = (793204325586926628427 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 7) = N3.frac (793204325586926628427) (631015271653915755625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P07U = N3.frac (793204325586926628427) (631015271653915755625) := rfl
  have hInt9 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (793204325586926628427 : Int) * 631015271653915755625 = (793204325586926628427 : Int) * 631015271653915755625 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 7) = q11EdgeS003G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P07LogArgument_exact : q11EdgeS003G007082P07U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P07LogArgument := by
  have hBridge1 : q11EdgeS003G007082P07U = N3.frac (793204325586926628427) (631015271653915755625) := rfl
  have hInt2 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (793204325586926628427 : Int) * (793204325586926628427 : Int) * (398180273060465096921364114204614719140625 : Int) = (629173102129811105596411560706685724494329 : Int) * 631015271653915755625 * 631015271653915755625 := rfl
  have hBridge6 : (q11EdgeS003G007082P07U * q11EdgeS003G007082P07U) = N3.frac (629173102129811105596411560706685724494329) (398180273060465096921364114204614719140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07U ^ 2) = (q11EdgeS003G007082P07U * q11EdgeS003G007082P07U) := pow_two q11EdgeS003G007082P07U
  have hBridge8 : (q11EdgeS003G007082P07U ^ 2) = N3.frac (629173102129811105596411560706685724494329) (398180273060465096921364114204614719140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224658624870000000 : Int) * (224658624870000000 : Int) * (1019341499034790648118692132363813681 : Int) = (50471497728479382516900000000000000 : Int) * 1009624434646265209 * 1009624434646265209 := rfl
  have hBridge14 : (q11EdgeS003G007082Y * q11EdgeS003G007082Y) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G007082Y ^ 2) = (q11EdgeS003G007082Y * q11EdgeS003G007082Y) := pow_two q11EdgeS003G007082Y
  have hBridge16 : (q11EdgeS003G007082Y ^ 2) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := hBridge15.trans hBridge14
  have hInt17 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((629173102129811105596411560706685724494329 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 398180273060465096921364114204614719140625) * (398180273060465096921364114204614719140625 : Int) = (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P07U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P07LogArgument = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := rfl
  have hInt23 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 = (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 := rfl
  have hBridge26 : ((q11EdgeS003G007082P07U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P07AtanArgument_exact : q11EdgeS003G007082P07U / q11EdgeS003G007082Y = q11EdgeS003G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P07U = N3.frac (793204325586926628427) (631015271653915755625) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (793204325586926628427 : Int) * 1009624434646265209 * (140411640543750000000 : Int) = (793204325586926628427 : Int) * 631015271653915755625 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P07U / q11EdgeS003G007082Y) = N3.frac (793204325586926628427) (140411640543750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P07AtanArgument = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hInt10 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (793204325586926628427 : Int) * 140411640543750000000 = (793204325586926628427 : Int) * 140411640543750000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P07U / q11EdgeS003G007082Y) = q11EdgeS003G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P07LogK : Int := 1
def q11EdgeS003G007082P07LogDown : Rat := ((223975336411 : Rat) / 274877906944)
def q11EdgeS003G007082P07LogUp : Rat := ((895901345645 : Rat) / 1099511627776)
def q11EdgeS003G007082P07LogY : Rat := ((-50902570533 : Rat) / 498853243355)
theorem q11EdgeS003G007082P07LogK_exact : logRed q11EdgeS003G007082P07LogArgument = q11EdgeS003G007082P07LogK := by
  have hBridge1 : q11EdgeS003G007082P07LogArgument = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := rfl
  have hInt2 : (398180273060465096921364114204614719140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (143368562662189616148167099036794676859769 : Int) * 648888530929998364392075623206685724494329 + (-233638435406082171085715564259746882500272 : Int) * 398180273060465096921364114204614719140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P07LogArgument.num = (648888530929998364392075623206685724494329 : Int) ∧ q11EdgeS003G007082P07LogArgument.den = (398180273060465096921364114204614719140625 : Nat) := N3.canonical hInt2 (143368562662189616148167099036794676859769) (-233638435406082171085715564259746882500272) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 648888530929998364392075623206685724494329 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (648888530929998364392075623206685724494329 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 648888530929998364392075623206685724494329 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 398180273060465096921364114204614719140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (398180273060465096921364114204614719140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 398180273060465096921364114204614719140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (648888530929998364392075623206685724494329 : Int) * 1 * (398180273060465096921364114204614719140625 : Int) = (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (398180273060465096921364114204614719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398180273060465096921364114204614719140624 rfl
  have hInt41 : (4 : Int) * 398180273060465096921364114204614719140625 < (648888530929998364392075623206685724494329 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353944500548134705490770412801598296920486 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 648888530929998364392075623206685724494329 : Int) - (Nat.log2 398180273060465096921364114204614719140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G007082P07LogDown_exact : rdn (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK) = q11EdgeS003G007082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogArgument = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := rfl
  have hInt10 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796360546120930193842728228409229438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648888530929998364392075623206685724494329 : Int) * 1 * (796360546120930193842728228409229438281250 : Int) = (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK) = N3.frac (648888530929998364392075623206685724494329) (796360546120930193842728228409229438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (796360546120930193842728228409229438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (895901345644 : Int) * 796360546120930193842728228409229438281250 ≤ (648888530929998364392075623206685724494329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 487739725058682011259818559511431736507304 rfl
  have hInt18 : (648888530929998364392075623206685724494329 : Int) * 1099511627776 < ((895901345644 : Int)+1) * 796360546120930193842728228409229438281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308620821062248182582909668897797701773945 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK)) = N3.frac (895901345644) 1099511627776 := root129_rdn_cert (895901345644 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P07LogDown = N3.frac (223975336411) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895901345644 : Int) * 274877906944 = (223975336411 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK)) = q11EdgeS003G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P07LogUp_exact : rup (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK) = q11EdgeS003G007082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogArgument = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := rfl
  have hInt10 : (398180273060465096921364114204614719140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (796360546120930193842728228409229438281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (648888530929998364392075623206685724494329 : Int) * 1 * (796360546120930193842728228409229438281250 : Int) = (648888530929998364392075623206685724494329 : Int) * 398180273060465096921364114204614719140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK) = N3.frac (648888530929998364392075623206685724494329) (796360546120930193842728228409229438281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (796360546120930193842728228409229438281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((895901345645 : Int)-1) * 796360546120930193842728228409229438281250 < (648888530929998364392075623206685724494329 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 487739725058682011259818559511431736507303 rfl
  have hInt18 : (648888530929998364392075623206685724494329 : Int) * 1099511627776 ≤ (895901345645 : Int) * 796360546120930193842728228409229438281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 308620821062248182582909668897797701773946 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK)) = N3.frac (895901345645) 1099511627776 := root129_rup_cert (895901345645 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P07LogUp = N3.frac (895901345645) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (895901345645 : Int) * 1099511627776 = (895901345645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P07LogArgument / pow2z q11EdgeS003G007082P07LogK)) = q11EdgeS003G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P07LogY_exact : logCoordinate q11EdgeS003G007082P07LogDown = q11EdgeS003G007082P07LogY := by
  have hBridge1 : q11EdgeS003G007082P07LogDown = N3.frac (223975336411) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((223975336411 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-50902570533 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P07LogDown - (1 : Rat)) = N3.frac (-50902570533) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((223975336411 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (498853243355 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P07LogDown + (1 : Rat)) = N3.frac (498853243355) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-50902570533 : Int) * 274877906944 * (498853243355 : Int) = (-50902570533 : Int) * 274877906944 * (498853243355 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P07LogDown - (1 : Rat)) / (q11EdgeS003G007082P07LogDown + (1 : Rat))) = N3.frac (-50902570533) (498853243355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P07LogDown = ((q11EdgeS003G007082P07LogDown - (1 : Rat)) / (q11EdgeS003G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P07LogDown = N3.frac (-50902570533) (498853243355) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt23 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-50902570533 : Int) * 498853243355 = (-50902570533 : Int) * 498853243355 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P07LogDown = q11EdgeS003G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P07LogH0 : Rat := ((73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468 : Rat) / 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125)
def q11EdgeS003G007082P07LogH1 : Rat := ((297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461 : Rat) / 885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375)
def q11EdgeS003G007082P07LogH2 : Rat := ((239112159619229581624772427895415476534715386080834142334826825955184608 : Rat) / 1186663341368212733969806957186155990682209555097556986628851730236203125)
def q11EdgeS003G007082P07LogH3 : Rat := ((686778121426151385253214706008692277685123906247 : Rat) / 4768501525429729990415997579176761070538747648125)
def q11EdgeS003G007082P07LogH4 : Rat := ((2760719787645634727353076 : Rat) / 24636601282174482313946475)
def q11EdgeS003G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P07LogP1 : Rat := ((2591071686867039904089 : Rat) / 248854558405802851656025)
def q11EdgeS003G007082P07LogP2 : Rat := ((6713652486484007688986085243390662318919921 : Rat) / 61928591239347142732675293236061832084918800625)
def q11EdgeS003G007082P07LogP3 : Rat := ((17395554873193214622706109917622797662425527482611320633911456969 : Rat) / 15411212225561204337270220223196831047820903312955285540634438055015625)
def q11EdgeS003G007082P07LogP4 : Rat := ((45073129709272899045043355470392921315827732519918332985224100641075496065320010646241 : Rat) / 3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625)
def q11EdgeS003G007082P07LogP5 : Rat := ((116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449 : Rat) / 954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625)
def q11EdgeS003G007082P07LogP6 : Rat := ((302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961 : Rat) / 237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625)
theorem q11EdgeS003G007082P07LogH6_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 6 0 = q11EdgeS003G007082P07LogH6 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P07LogH5_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 5 1 = q11EdgeS003G007082P07LogH5 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 248854558405802851656025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH6)) = q11EdgeS003G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 5 0 q11EdgeS003G007082P07LogH6 q11EdgeS003G007082P07LogH5 q11EdgeS003G007082P07LogH6_exact hBridge32
theorem q11EdgeS003G007082P07LogH4_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 4 2 = q11EdgeS003G007082P07LogH4 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH4 = N3.frac (2760719787645634727353076) (24636601282174482313946475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2737400142463831368216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (1 : Int) * (2737400142463831368216275 : Int) = (2591071686867039904089 : Int) * 248854558405802851656025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH5) = N3.frac (2591071686867039904089) (2737400142463831368216275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2737400142463831368216275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24636601282174482313946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2737400142463831368216275 + (2591071686867039904089 : Int) * 9) * (24636601282174482313946475 : Int) = (2760719787645634727353076 : Int) * 9 * 2737400142463831368216275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH5)) = N3.frac (2760719787645634727353076) (24636601282174482313946475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24636601282174482313946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24636601282174482313946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2760719787645634727353076 : Int) * 24636601282174482313946475 = (2760719787645634727353076 : Int) * 24636601282174482313946475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH5)) = q11EdgeS003G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 4 1 q11EdgeS003G007082P07LogH5 q11EdgeS003G007082P07LogH4 q11EdgeS003G007082P07LogH5_exact hBridge32
theorem q11EdgeS003G007082P07LogH3_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 3 3 = q11EdgeS003G007082P07LogH3 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH3 = N3.frac (686778121426151385253214706008692277685123906247) (4768501525429729990415997579176761070538747648125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH4 = N3.frac (2760719787645634727353076) (24636601282174482313946475) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24636601282174482313946475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (681214503632818570059428225596680152934106806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (2760719787645634727353076 : Int) * (681214503632818570059428225596680152934106806875 : Int) = (794802541904687884826640058858874964431014196 : Int) * 248854558405802851656025 * 24636601282174482313946475 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH4) = N3.frac (794802541904687884826640058858874964431014196) (681214503632818570059428225596680152934106806875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (681214503632818570059428225596680152934106806875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4768501525429729990415997579176761070538747648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 681214503632818570059428225596680152934106806875 + (794802541904687884826640058858874964431014196 : Int) * 7) * (4768501525429729990415997579176761070538747648125 : Int) = (686778121426151385253214706008692277685123906247 : Int) * 7 * 681214503632818570059428225596680152934106806875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH4)) = N3.frac (686778121426151385253214706008692277685123906247) (4768501525429729990415997579176761070538747648125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4768501525429729990415997579176761070538747648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4768501525429729990415997579176761070538747648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (686778121426151385253214706008692277685123906247 : Int) * 4768501525429729990415997579176761070538747648125 = (686778121426151385253214706008692277685123906247 : Int) * 4768501525429729990415997579176761070538747648125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH4)) = q11EdgeS003G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 3 2 q11EdgeS003G007082P07LogH4 q11EdgeS003G007082P07LogH3 q11EdgeS003G007082P07LogH4_exact hBridge32
theorem q11EdgeS003G007082P07LogH2_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 2 4 = q11EdgeS003G007082P07LogH2 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH2 = N3.frac (239112159619229581624772427895415476534715386080834142334826825955184608) (1186663341368212733969806957186155990682209555097556986628851730236203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH3 = N3.frac (686778121426151385253214706008692277685123906247) (4768501525429729990415997579176761070538747648125) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4768501525429729990415997579176761070538747648125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (686778121426151385253214706008692277685123906247 : Int) * (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) = (1779491345587034830811036458184278398273475061322745009056479907943983 : Int) * 248854558405802851656025 * 4768501525429729990415997579176761070538747648125 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH3) = N3.frac (1779491345587034830811036458184278398273475061322745009056479907943983) (1186663341368212733969806957186155990682209555097556986628851730236203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1186663341368212733969806957186155990682209555097556986628851730236203125 + (1779491345587034830811036458184278398273475061322745009056479907943983 : Int) * 5) * (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) = (239112159619229581624772427895415476534715386080834142334826825955184608 : Int) * 5 * 1186663341368212733969806957186155990682209555097556986628851730236203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH3)) = N3.frac (239112159619229581624772427895415476534715386080834142334826825955184608) (1186663341368212733969806957186155990682209555097556986628851730236203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (239112159619229581624772427895415476534715386080834142334826825955184608 : Int) * 1186663341368212733969806957186155990682209555097556986628851730236203125 = (239112159619229581624772427895415476534715386080834142334826825955184608 : Int) * 1186663341368212733969806957186155990682209555097556986628851730236203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH3)) = q11EdgeS003G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 2 3 q11EdgeS003G007082P07LogH3 q11EdgeS003G007082P07LogH2 q11EdgeS003G007082P07LogH3_exact hBridge32
theorem q11EdgeS003G007082P07LogH1_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 1 5 = q11EdgeS003G007082P07LogH1 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH1 = N3.frac (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461) (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH2 = N3.frac (239112159619229581624772427895415476534715386080834142334826825955184608) (1186663341368212733969806957186155990682209555097556986628851730236203125) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1186663341368212733969806957186155990682209555097556986628851730236203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (239112159619229581624772427895415476534715386080834142334826825955184608 : Int) * (295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125 : Int) = (619556746775018094024344189325301893124191135840073711892302760816833568392416646332609062112 : Int) * 248854558405802851656025 * 1186663341368212733969806957186155990682209555097556986628851730236203125 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH2) = N3.frac (619556746775018094024344189325301893124191135840073711892302760816833568392416646332609062112) (295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125 + (619556746775018094024344189325301893124191135840073711892302760816833568392416646332609062112 : Int) * 3) * (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 : Int) = (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461 : Int) * 3 * 295306581792541063044915682416419742728593025134797247012661539067297297409420337868314530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH2)) = N3.frac (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461) (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461 : Int) * 885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 = (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461 : Int) * 885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH2)) = q11EdgeS003G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 1 4 q11EdgeS003G007082P07LogH2 q11EdgeS003G007082P07LogH1 q11EdgeS003G007082P07LogH2_exact hBridge32
theorem q11EdgeS003G007082P07LogH0_exact : hsum (q11EdgeS003G007082P07LogY ^ 2) 0 6 = q11EdgeS003G007082P07LogH0 := by
  have hBridge1 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt2 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge6 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge8 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P07LogH0 = N3.frac (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468) (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P07LogH1 = N3.frac (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461) (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375) := rfl
  have hInt19 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2591071686867039904089 : Int) * (297165252032866117326988714984395648407965598542317468148338447349747798114597587807312357264461 : Int) * (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) = (256658823621022489885291404560187204300915466457437707548703004888085979583471500055681833409714724402229589282760343 : Int) * 248854558405802851656025 * 885919745377623189134747047249259228185779075404391741037984617201891892228261013604943590234375 := rfl
  have hBridge23 : ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH1) = N3.frac (256658823621022489885291404560187204300915466457437707548703004888085979583471500055681833409714724402229589282760343) (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 + (256658823621022489885291404560187204300915466457437707548703004888085979583471500055681833409714724402229589282760343 : Int) * 1) * (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) = (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468 : Int) * 1 * 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH1)) = N3.frac (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468) (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468 : Int) * 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 = (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468 : Int) * 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P07LogY ^ 2) * q11EdgeS003G007082P07LogH1)) = q11EdgeS003G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 0 5 q11EdgeS003G007082P07LogH1 q11EdgeS003G007082P07LogH0 q11EdgeS003G007082P07LogH1_exact hBridge32
theorem q11EdgeS003G007082P07LogP0_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P07LogP0 := by
  have hBridge1 : q11EdgeS003G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P07LogP1_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P07LogP1 := by
  have hBridge1 : q11EdgeS003G007082P07LogP1 = N3.frac (2591071686867039904089) (248854558405802851656025) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2591071686867039904089 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 1 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP0 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2591071686867039904089 : Int) * 248854558405802851656025 = (2591071686867039904089 : Int) * 248854558405802851656025 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP0 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 0 q11EdgeS003G007082P07LogP0 q11EdgeS003G007082P07LogP1 q11EdgeS003G007082P07LogP0_exact hBridge19
theorem q11EdgeS003G007082P07LogP2_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P07LogP2 := by
  have hBridge1 : q11EdgeS003G007082P07LogP2 = N3.frac (6713652486484007688986085243390662318919921) (61928591239347142732675293236061832084918800625) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP1 = N3.frac (2591071686867039904089) (248854558405802851656025) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61928591239347142732675293236061832084918800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2591071686867039904089 : Int) * (2591071686867039904089 : Int) * (61928591239347142732675293236061832084918800625 : Int) = (6713652486484007688986085243390662318919921 : Int) * 248854558405802851656025 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP1 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (6713652486484007688986085243390662318919921) (61928591239347142732675293236061832084918800625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61928591239347142732675293236061832084918800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61928591239347142732675293236061832084918800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6713652486484007688986085243390662318919921 : Int) * 61928591239347142732675293236061832084918800625 = (6713652486484007688986085243390662318919921 : Int) * 61928591239347142732675293236061832084918800625 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP1 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 1 q11EdgeS003G007082P07LogP1 q11EdgeS003G007082P07LogP2 q11EdgeS003G007082P07LogP1_exact hBridge19
theorem q11EdgeS003G007082P07LogP3_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P07LogP3 := by
  have hBridge1 : q11EdgeS003G007082P07LogP3 = N3.frac (17395554873193214622706109917622797662425527482611320633911456969) (15411212225561204337270220223196831047820903312955285540634438055015625) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP2 = N3.frac (6713652486484007688986085243390662318919921) (61928591239347142732675293236061832084918800625) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (61928591239347142732675293236061832084918800625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15411212225561204337270220223196831047820903312955285540634438055015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6713652486484007688986085243390662318919921 : Int) * (2591071686867039904089 : Int) * (15411212225561204337270220223196831047820903312955285540634438055015625 : Int) = (17395554873193214622706109917622797662425527482611320633911456969 : Int) * 61928591239347142732675293236061832084918800625 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP2 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (17395554873193214622706109917622797662425527482611320633911456969) (15411212225561204337270220223196831047820903312955285540634438055015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15411212225561204337270220223196831047820903312955285540634438055015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15411212225561204337270220223196831047820903312955285540634438055015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17395554873193214622706109917622797662425527482611320633911456969 : Int) * 15411212225561204337270220223196831047820903312955285540634438055015625 = (17395554873193214622706109917622797662425527482611320633911456969 : Int) * 15411212225561204337270220223196831047820903312955285540634438055015625 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP2 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 2 q11EdgeS003G007082P07LogP2 q11EdgeS003G007082P07LogP3 q11EdgeS003G007082P07LogP2_exact hBridge19
theorem q11EdgeS003G007082P07LogP4_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P07LogP4 := by
  have hBridge1 : q11EdgeS003G007082P07LogP4 = N3.frac (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241) (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP3 = N3.frac (17395554873193214622706109917622797662425527482611320633911456969) (15411212225561204337270220223196831047820903312955285540634438055015625) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (15411212225561204337270220223196831047820903312955285540634438055015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17395554873193214622706109917622797662425527482611320633911456969 : Int) * (2591071686867039904089 : Int) * (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 : Int) = (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241 : Int) * 15411212225561204337270220223196831047820903312955285540634438055015625 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP3 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241) (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241 : Int) * 3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 = (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241 : Int) * 3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP3 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 3 q11EdgeS003G007082P07LogP3 q11EdgeS003G007082P07LogP4 q11EdgeS003G007082P07LogP3_exact hBridge19
theorem q11EdgeS003G007082P07LogP5_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P07LogP5 := by
  have hBridge1 : q11EdgeS003G007082P07LogP5 = N3.frac (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449) (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP4 = N3.frac (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241) (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45073129709272899045043355470392921315827732519918332985224100641075496065320010646241 : Int) * (2591071686867039904089 : Int) * (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 : Int) = (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449 : Int) * 3835150412890143675907995875537918736734974352399964246917682325549315550771692699588500390625 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP4 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449) (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449 : Int) * 954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 = (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449 : Int) * 954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP4 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 4 q11EdgeS003G007082P07LogP4 q11EdgeS003G007082P07LogP5 q11EdgeS003G007082P07LogP4_exact hBridge19
theorem q11EdgeS003G007082P07LogP6_exact : (q11EdgeS003G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P07LogP6 := by
  have hBridge1 : q11EdgeS003G007082P07LogP6 = N3.frac (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961) (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625) := rfl
  have hBridge2 : q11EdgeS003G007082P07LogP5 = N3.frac (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449) (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625) := rfl
  have hBridge3 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hInt4 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge8 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge10 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge9.trans hBridge8
  have hInt11 : (954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116787710228182622422867307843709680334163313362761624512050361249526635717264467636976776342135255548379449 : Int) * (2591071686867039904089 : Int) * (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 : Int) = (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961 : Int) * 954394662419609181105181565372153024447171981830963504764848430739437023694211084888200928375711407327784640634765625 * 248854558405802851656025 := rfl
  have hBridge15 : (q11EdgeS003G007082P07LogP5 * (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961) (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961 : Int) * 237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 = (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961 : Int) * 237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 := rfl
  have hBridge19 : (q11EdgeS003G007082P07LogP5 * (q11EdgeS003G007082P07LogY ^ 2)) = q11EdgeS003G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07LogY ^ 2) 5 q11EdgeS003G007082P07LogP5 q11EdgeS003G007082P07LogP6 q11EdgeS003G007082P07LogP5_exact hBridge19
def q11EdgeS003G007082P07LogPositive : QI := ⟨((536953206831 : Rat) / 1099511627776), ((268476603417 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P07LogPositive_exact : logPos q11EdgeS003G007082P07LogArgument q11EdgeS003G007082P07LogK = q11EdgeS003G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P07LogArgument q11EdgeS003G007082P07LogK q11EdgeS003G007082P07LogDown q11EdgeS003G007082P07LogUp q11EdgeS003G007082P07LogY q11EdgeS003G007082P07LogH0 q11EdgeS003G007082P07LogP6 q11EdgeS003G007082P07LogPositive
    q11EdgeS003G007082P07LogDown_exact q11EdgeS003G007082P07LogUp_exact q11EdgeS003G007082P07LogY_exact q11EdgeS003G007082P07LogH0_exact q11EdgeS003G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07LogDown = N3.frac (223975336411) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G007082P07LogUp = N3.frac (895901345645) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P07LogY = N3.frac (-50902570533) (498853243355) := rfl
  have hBridge7 : q11EdgeS003G007082P07LogH0 = N3.frac (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468) (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125) := rfl
  have hBridge8 : q11EdgeS003G007082P07LogP6 = N3.frac (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961) (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (223975336411 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223975336410 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (498853243355 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 498853243354 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-50902570533 : Int) * 1 < (0 : Int) * 498853243355 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50902570532 rfl
  have hBridge16 : q11EdgeS003G007082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082P07LogY) = N3.frac (50902570533) (498853243355) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-50902570533) (498853243355))
  have hInt18 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-50902570533 : Int) * (73745047829930929434984271938215970086733158067441627574442032171824736804037725036447153318339493088641646918159713468 : Int) * (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) = (-3753812498622517724082532740080691035526952706077785418468353250746163840481691297860611217513841049384047453412906893363940038444 : Int) * 498853243355 * 73488389006309906945098980533655782882432242600984189866893329166936650824454253536391471484929778364239417328876953125 := rfl
  have hBridge22 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0) = N3.frac (-3753812498622517724082532740080691035526952706077785418468353250746163840481691297860611217513841049384047453412906893363940038444) (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3753812498622517724082532740080691035526952706077785418468353250746163840481691297860611217513841049384047453412906893363940038444 : Int) * (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) = (-7507624997245035448165065480161382071053905412155570836936706501492327680963382595721222435027682098768094906825813786727880076888 : Int) * 1 * 36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) = N3.frac (-7507624997245035448165065480161382071053905412155570836936706501492327680963382595721222435027682098768094906825813786727880076888) (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118480370163571636714586693615417788362276129349474182570161394846564756093517357295064250705533185620576315437816262901536519910519865210296522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50902570533 : Int) * (302605329346276197272137585539181237311145258393090900728648547820818023352367639896981677561073298063385749708313436560338666961 : Int) * (118480370163571636714586693615417788362276129349474182570161394846564756093517357295064250705533185620576315437816262901536519910519865210296522216796875 : Int) = (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 498853243355 * 237505462261287128911838632372517369542353487640730230669668439859841624690557700814458305358557100165606310148866813718777009214218994140625 := rfl
  have hBridge32 : ((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) = N3.frac (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213) (118480370163571636714586693615417788362276129349474182570161394846564756093517357295064250705533185620576315437816262901536519910519865210296522216796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (498853243355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-50902570533 : Int) * (-50902570533 : Int) * (248854558405802851656025 : Int) = (2591071686867039904089 : Int) * 498853243355 * 498853243355 := rfl
  have hBridge37 : (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) = N3.frac (2591071686867039904089) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082P07LogY ^ 2) = (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogY) := pow_two q11EdgeS003G007082P07LogY
  have hBridge39 : (q11EdgeS003G007082P07LogY ^ 2) = N3.frac (2591071686867039904089) (248854558405802851656025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 248854558405802851656025 - (2591071686867039904089 : Int) * 1) * (248854558405802851656025 : Int) = (246263486718935811751936 : Int) * 1 * 248854558405802851656025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2)) = N3.frac (246263486718935811751936) (248854558405802851656025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (118480370163571636714586693615417788362276129349474182570161394846564756093517357295064250705533185620576315437816262901536519910519865210296522216796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (248854558405802851656025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (117246753489852718127363795731226475690734797319204985927784920826980737200880583938219543181039220378136098239375792100120082070305900802867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (246263486718935811751936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 248854558405802851656025 * (117246753489852718127363795731226475690734797319204985927784920826980737200880583938219543181039220378136098239375792100120082070305900802867200000000000 : Int) = (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 118480370163571636714586693615417788362276129349474182570161394846564756093517357295064250705533185620576315437816262901536519910519865210296522216796875 * (246263486718935811751936 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))) = N3.frac (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213) (117246753489852718127363795731226475690734797319204985927784920826980737200880583938219543181039220378136098239375792100120082070305900802867200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (117246753489852718127363795731226475690734797319204985927784920826980737200880583938219543181039220378136098239375792100120082070305900802867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * (58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 : Int) = (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 1 * 117246753489852718127363795731226475690734797319204985927784920826980737200880583938219543181039220378136098239375792100120082070305900802867200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2)))) = N3.frac (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213) (58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G007082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G007082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((895901345645 : Int) * 274877906944 - (223975336411 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (895901345644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (223975336411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (895901345644 : Int) = (1 : Int) * 1099511627776 * (223975336411 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) / q11EdgeS003G007082P07LogDown) = N3.frac (1) (895901345644) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7507624997245035448165065480161382071053905412155570836936706501492327680963382595721222435027682098768094906825813786727880076888 : Int) * 58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 - (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375) * (902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000 : Int) = (-184885390880217541930677658405408035586412137577649007035779877648340593633561653865476609227729977649984453170012525880565479784722310251865569254892797 : Int) * 36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 * 58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) = N3.frac (-184885390880217541930677658405408035586412137577649007035779877648340593633561653865476609227729977649984453170012525880565479784722310251865569254892797) (902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-184885390880217541930677658405408035586412137577649007035779877648340593633561653865476609227729977649984453170012525880565479784722310251865569254892797 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000) * (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Int) = (21527728761073226312796588219179917078712668372041871705546202751172954727634477813833919939531862246913340185481374070350148706511884932509789352249743764192151 : Int) * 902800001871865929580701227130443862818657939357878391643943890367751676446780496324290482494001996911647956443193599170924631941355436182077440000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogK : Rat) * L2.lo)) = N3.frac (21527728761073226312796588219179917078712668372041871705546202751172954727634477813833919939531862246913340185481374070350148706511884932509789352249743764192151) (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7507624997245035448165065480161382071053905412155570836936706501492327680963382595721222435027682098768094906825813786727880076888 : Int) * 58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 + (15403389120710518912544005643588493767300782782362819814220533799217212879451534902402854695861196969854425429314508880984259905349499260213 : Int) * 36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375) * (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) = (-924426954398715587728798872114508401062948059848080714630415513990313005962728818543947509763679848626759641516705047886712964555939975233904023388391183 : Int) * 36659921204731622639830866360718196026053014872527164230176862992739968493600139124454364073218217941422139882245658766116552734375 * 58623376744926359063681897865613237845367398659602492963892460413490368600440291969109771590519610189068049119687896050060041035152950401433600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) = N3.frac (-924426954398715587728798872114508401062948059848080714630415513990313005962728818543947509763679848626759641516705047886712964555939975233904023388391183) (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (895901345644 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-924426954398715587728798872114508401062948059848080714630415513990313005962728818543947509763679848626759641516705047886712964555939975233904023388391183 : Int) * 895901345644 + (1 : Int) * 4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000) * (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) = (-924426954393677086524054576444265624807247861735952239019544929054625625391538711340360854312781238465513254459751174781926327901909693412515223388391183 : Int) * 4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 * 895901345644 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) / q11EdgeS003G007082P07LogDown)) = N3.frac (-924426954393677086524054576444265624807247861735952239019544929054625625391538711340360854312781238465513254459751174781926327901909693412515223388391183) (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-924426954393677086524054576444265624807247861735952239019544929054625625391538711340360854312781238465513254459751174781926327901909693412515223388391183 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000) * (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Int) = (21527728761145595679338069816759349527664976304541334747279090923866965809025974663822796406407863733886293933555411810637837288581394950504586676915559967130729 : Int) * 4514000009359329647903506135652219314093289696789391958219719451838758382233902481621452412470009984558239782215967995854623159706777180910387200000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) / q11EdgeS003G007082P07LogDown)) + ((q11EdgeS003G007082P07LogK : Rat) * L2.hi)) = N3.frac (21527728761145595679338069816759349527664976304541334747279090923866965809025974663822796406407863733886293933555411810637837288581394950504586676915559967130729) (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (536953206831 : Int) * 44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 ≤ (21527728761073226312796588219179917078712668372041871705546202751172954727634477813833919939531862246913340185481374070350148706511884932509789352249743764192151 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18615431604056802558449006995678722393303991967898600153346617003435573270792048962998432325603495573806057733483358971208796614644799189420413845817447652786176 rfl
  have hInt115 : (21527728761073226312796588219179917078712668372041871705546202751172954727634477813833919939531862246913340185481374070350148706511884932509789352249743764192151 : Int) * 1099511627776 < ((536953206831 : Int)+1) * 44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25466599737342901034358670110299981845888290227310305688642830768427301555710904959086063889923945681645502639719453488309007679366696717907586154182552347213823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogK : Rat) * L2.lo))) = N3.frac (536953206831) 1099511627776 := root129_rdn_cert (536953206831 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((536953206834 : Int)-1) * 44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 < (21527728761145595679338069816759349527664976304541334747279090923866965809025974663822796406407863733886293933555411810637837288581394950504586676915559967130729 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10022328928399818154144406189507434569401168839160883021938040727056548274232192707041580386377447494548397775650941455989514690820465317285942362448898979528703 rfl
  have hInt119 : (21527728761145595679338069816759349527664976304541334747279090923866965809025974663822796406407863733886293933555411810637837288581394950504586676915559967130729 : Int) * 1099511627776 ≤ (536953206834 : Int) * 44082031341399703592807677105978704239192282195208905841989447771862874826502953922084496215527441255451560373202812459517804294011495907328000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34059702412999885438663270916471269669791113356048022820051407044806326552270761215042915829149993760903162597551871003528289603191030590042057637551101020471296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) / q11EdgeS003G007082P07LogDown)) + ((q11EdgeS003G007082P07LogK : Rat) * L2.hi))) = N3.frac (536953206834) 1099511627776 := root129_rup_cert (536953206834 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082P07LogPositive.lo = N3.frac (536953206831) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G007082P07LogPositive.hi = N3.frac (268476603417) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (536953206831 : Int) * 1099511627776 = (536953206831 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogK : Rat) * L2.lo))) = q11EdgeS003G007082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (536953206834 : Int) * 549755813888 = (268476603417 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082P07LogY * q11EdgeS003G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P07LogY) * q11EdgeS003G007082P07LogP6) / ((1 : Rat) - (q11EdgeS003G007082P07LogY ^ 2))))) + ((q11EdgeS003G007082P07LogUp - q11EdgeS003G007082P07LogDown) / q11EdgeS003G007082P07LogDown)) + ((q11EdgeS003G007082P07LogK : Rat) * L2.hi))) = q11EdgeS003G007082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082P07LogValue : QI := ⟨((536953206831 : Rat) / 1099511627776), ((268476603417 : Rat) / 549755813888)⟩
theorem q11EdgeS003G007082P07LogValue_exact : logI q11EdgeS003G007082P07LogArgument = q11EdgeS003G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P07LogArgument q11EdgeS003G007082P07LogK q11EdgeS003G007082P07LogPositive q11EdgeS003G007082P07LogValue q11EdgeS003G007082P07LogK_exact q11EdgeS003G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07LogArgument = N3.frac (648888530929998364392075623206685724494329) (398180273060465096921364114204614719140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (398180273060465096921364114204614719140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398180273060465096921364114204614719140624 rfl
  have hInt7 : (0 : Int) * 398180273060465096921364114204614719140625 < (648888530929998364392075623206685724494329 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 648888530929998364392075623206685724494328 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P07LogPositive.lo = N3.frac (536953206831) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G007082P07LogPositive.hi = N3.frac (268476603417) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G007082P07LogValue.lo = N3.frac (536953206831) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G007082P07LogValue.hi = N3.frac (268476603417) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (536953206831 : Int) * 1099511627776 = (536953206831 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G007082P07LogPositive.lo = q11EdgeS003G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (268476603417 : Int) * 549755813888 = (268476603417 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G007082P07LogPositive.hi = q11EdgeS003G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P07AtanMagnitude : Rat := ((793204325586926628427 : Rat) / 140411640543750000000)
def q11EdgeS003G007082P07AtanReduced : Rat := ((140411640543750000000 : Rat) / 793204325586926628427)
def q11EdgeS003G007082P07AtanRatio : Rat := ((-231557763411926628427 : Rat) / 3313228942891456513708)
def q11EdgeS003G007082P07AtanDown : Rat := ((-76843604159 : Rat) / 1099511627776)
def q11EdgeS003G007082P07AtanUp : Rat := ((-38421802079 : Rat) / 549755813888)
def q11EdgeS003G007082P07AtanIndex : Nat := 1
theorem q11EdgeS003G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P07AtanArgument = q11EdgeS003G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P07AtanArgument = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (140411640543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140411640543749999999 rfl
  have hInt5 : (0 : Int) * 140411640543750000000 ≤ (793204325586926628427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793204325586926628427 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P07AtanMagnitude = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hInt8 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793204325586926628427 : Int) * 140411640543750000000 = (793204325586926628427 : Int) * 140411640543750000000 := rfl
  have hBridge11 : q11EdgeS003G007082P07AtanArgument = q11EdgeS003G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P07AtanMagnitude = q11EdgeS003G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P07AtanMagnitude = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (140411640543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140411640543749999999 rfl
  have hInt5 : (1 : Int) * 140411640543750000000 < (793204325586926628427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652792685043176628426 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (140411640543750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 140411640543750000000 * (793204325586926628427 : Int) = (140411640543750000000 : Int) * 1 * (793204325586926628427 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P07AtanMagnitude) = N3.frac (140411640543750000000) (793204325586926628427) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P07AtanReduced = N3.frac (140411640543750000000) (793204325586926628427) := rfl
  have hInt14 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (140411640543750000000 : Int) * 793204325586926628427 = (140411640543750000000 : Int) * 793204325586926628427 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P07AtanMagnitude) = q11EdgeS003G007082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P07AtanIndex_exact : atIdx q11EdgeS003G007082P07AtanReduced = q11EdgeS003G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P07AtanReduced = N3.frac (140411640543750000000) (793204325586926628427) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (793204325586926628427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793204325586926628426 rfl
  have hInt12 : (1 : Int) * 793204325586926628427 ≤ (140411640543750000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330088798763073371573 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (793204325586926628427 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793204325586926628426 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (140411640543750000000 : Int) * 8 < (3 : Int) * 793204325586926628427 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256319852410779885280 rfl
  have hBridge25 : q11EdgeS003G007082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P07AtanIndex]
theorem q11EdgeS003G007082P07AtanRatio_exact : (q11EdgeS003G007082P07AtanReduced - (q11EdgeS003G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P07AtanReduced * ((q11EdgeS003G007082P07AtanIndex : Rat) / 4)) = q11EdgeS003G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P07AtanReduced = N3.frac (140411640543750000000) (793204325586926628427) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3172817302347706513708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((140411640543750000000 : Int) * 4 - (1 : Int) * 793204325586926628427) * (3172817302347706513708 : Int) = (-231557763411926628427 : Int) * 793204325586926628427 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P07AtanReduced - ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-231557763411926628427) (3172817302347706513708) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140411640543750000000 : Int) * (1 : Int) * (793204325586926628427 : Int) = (35102910135937500000 : Int) * 793204325586926628427 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P07AtanReduced * ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (35102910135937500000) (793204325586926628427) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 793204325586926628427 + (35102910135937500000 : Int) * 1) * (793204325586926628427 : Int) = (828307235722864128427 : Int) * 1 * 793204325586926628427 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P07AtanReduced * ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (828307235722864128427) (793204325586926628427) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3172817302347706513708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (793204325586926628427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3313228942891456513708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (828307235722864128427 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-231557763411926628427 : Int) * 793204325586926628427 * (3313228942891456513708 : Int) = (-231557763411926628427 : Int) * 3172817302347706513708 * (828307235722864128427 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P07AtanReduced - ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P07AtanReduced * ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-231557763411926628427) (3313228942891456513708) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P07AtanRatio = N3.frac (-231557763411926628427) (3313228942891456513708) := rfl
  have hInt35 : (3313228942891456513708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3313228942891456513708 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-231557763411926628427 : Int) * 3313228942891456513708 = (-231557763411926628427 : Int) * 3313228942891456513708 := rfl
  have hBridge38 : ((q11EdgeS003G007082P07AtanReduced - ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P07AtanReduced * ((q11EdgeS003G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P07AtanDown_exact : rdn q11EdgeS003G007082P07AtanRatio = q11EdgeS003G007082P07AtanDown := by
  have hBridge1 : q11EdgeS003G007082P07AtanRatio = N3.frac (-231557763411926628427) (3313228942891456513708) := rfl
  have hInt2 : 0 < (3313228942891456513708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-76843604159 : Int) * 3313228942891456513708 ≤ (-231557763411926628427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2475758408289424923220 rfl
  have hInt4 : (-231557763411926628427 : Int) * 1099511627776 < ((-76843604159 : Int)+1) * 3313228942891456513708 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837470534602031590487 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P07AtanRatio) = N3.frac (-76843604159) 1099511627776 := root129_rdn_cert (-76843604159 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76843604159 : Int) * 1099511627776 = (-76843604159 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P07AtanRatio) = q11EdgeS003G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P07AtanUp_exact : rup q11EdgeS003G007082P07AtanRatio = q11EdgeS003G007082P07AtanUp := by
  have hBridge1 : q11EdgeS003G007082P07AtanRatio = N3.frac (-231557763411926628427) (3313228942891456513708) := rfl
  have hInt2 : 0 < (3313228942891456513708 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-76843604158 : Int)-1) * 3313228942891456513708 < (-231557763411926628427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475758408289424923219 rfl
  have hInt4 : (-231557763411926628427 : Int) * 1099511627776 ≤ (-76843604158 : Int) * 3313228942891456513708 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837470534602031590488 rfl
  have hBridge5 : (rup q11EdgeS003G007082P07AtanRatio) = N3.frac (-76843604158) 1099511627776 := root129_rup_cert (-76843604158 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P07AtanUp = N3.frac (-38421802079) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-76843604158 : Int) * 549755813888 = (-38421802079 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P07AtanRatio) = q11EdgeS003G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P07AtanH0 : Rat := ((1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G007082P07AtanH1 : Rat := ((351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G007082P07AtanH2 : Rat := ((174309898719511080000700532688925262137951047804214157394286680290880252499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G007082P07AtanH3 : Rat := ((144141183994796860151701164797840323300342010037055 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P07AtanH4 : Rat := ((13245039560259615182892407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P07AtanP1 : Rat := ((5904939500145082097281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P07AtanP2 : Rat := ((34868310500373652013975887813951453547592961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P07AtanP3 : Rat := ((205895263976979910152620095968511480463008852543462734531192839041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P07AtanP4 : Rat := ((1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P07AtanP5 : Rat := ((7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P07AtanP6 : Rat := ((42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P07AtanH6_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 6 0 = q11EdgeS003G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P07AtanH5_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 5 1 = q11EdgeS003G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5904939500145082097281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH6)) = q11EdgeS003G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 5 0 q11EdgeS003G007082P07AtanH6 q11EdgeS003G007082P07AtanH5 q11EdgeS003G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_48cabc923dae66e0 : q11EdgeS003G007082P07AtanH4 = N3.frac (13245039560259615182892407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanH4_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 4 2 = q11EdgeS003G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH4 = N3.frac (13245039560259615182892407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48cabc923dae66e0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5904939500145082097281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5904939500145082097281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH5) = N3.frac (-5904939500145082097281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5904939500145082097281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13245039560259615182892407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH5)) = N3.frac (13245039560259615182892407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13245039560259615182892407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13245039560259615182892407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH5)) = q11EdgeS003G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 4 1 q11EdgeS003G007082P07AtanH5 q11EdgeS003G007082P07AtanH4 q11EdgeS003G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d5af5571f0e8ecdb : q11EdgeS003G007082P07AtanH3 = N3.frac (144141183994796860151701164797840323300342010037055) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanH3_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 3 3 = q11EdgeS003G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH3 = N3.frac (144141183994796860151701164797840323300342010037055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5af5571f0e8ecdb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH4 = N3.frac (13245039560259615182892407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_48cabc923dae66e0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5904939500145082097281 : Int) * (13245039560259615182892407 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-78211157280361250066233377295956520799330245367 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH4) = N3.frac (-78211157280361250066233377295956520799330245367) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-78211157280361250066233377295956520799330245367 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144141183994796860151701164797840323300342010037055 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH4)) = N3.frac (144141183994796860151701164797840323300342010037055) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144141183994796860151701164797840323300342010037055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144141183994796860151701164797840323300342010037055 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH4)) = q11EdgeS003G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 3 2 q11EdgeS003G007082P07AtanH4 q11EdgeS003G007082P07AtanH3 q11EdgeS003G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e453cee994748acc : q11EdgeS003G007082P07AtanH2 = N3.frac (174309898719511080000700532688925262137951047804214157394286680290880252499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanH2_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 2 4 = q11EdgeS003G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH2 = N3.frac (174309898719511080000700532688925262137951047804214157394286680290880252499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e453cee994748acc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH3 = N3.frac (144141183994796860151701164797840323300342010037055) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5af5571f0e8ecdb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5904939500145082097281 : Int) * (144141183994796860151701164797840323300342010037055 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-121592138709793725609183976924734185793971597294423891950466727417821065 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH3) = N3.frac (-121592138709793725609183976924734185793971597294423891950466727417821065) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-121592138709793725609183976924734185793971597294423891950466727417821065 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174309898719511080000700532688925262137951047804214157394286680290880252499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH3)) = N3.frac (174309898719511080000700532688925262137951047804214157394286680290880252499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174309898719511080000700532688925262137951047804214157394286680290880252499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174309898719511080000700532688925262137951047804214157394286680290880252499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH3)) = q11EdgeS003G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 2 3 q11EdgeS003G007082P07AtanH3 q11EdgeS003G007082P07AtanH2 q11EdgeS003G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6f9ce5994bd4895 : q11EdgeS003G007082P07AtanH1 = N3.frac (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanH1_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 1 5 = q11EdgeS003G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH1 = N3.frac (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6f9ce5994bd4895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH2 = N3.frac (174309898719511080000700532688925262137951047804214157394286680290880252499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e453cee994748acc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5904939500145082097281 : Int) * (174309898719511080000700532688925262137951047804214157394286680290880252499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1029289406215129642666861966987295001177964766638329084416287372598325638374882844670181761355219 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH2) = N3.frac (-1029289406215129642666861966987295001177964766638329084416287372598325638374882844670181761355219) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1029289406215129642666861966987295001177964766638329084416287372598325638374882844670181761355219 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH2)) = N3.frac (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH2)) = q11EdgeS003G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 1 4 q11EdgeS003G007082P07AtanH2 q11EdgeS003G007082P07AtanH1 q11EdgeS003G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6bb7866a5ce1ac69 : q11EdgeS003G007082P07AtanH0 = N3.frac (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanH0_exact : hsum (-q11EdgeS003G007082P07AtanDown ^ 2) 0 6 = q11EdgeS003G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge8 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (-5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P07AtanH0 = N3.frac (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6bb7866a5ce1ac69
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P07AtanH1 = N3.frac (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6f9ce5994bd4895
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-5904939500145082097281 : Int) * (351408571520735033952511719550988803908268281422209377956845577918067929115430807909118562583179821 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-2075046354662346463578776103294079195485876898855481544973350414455412645472311233878957755131935724129485281444638166701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH1) = N3.frac (-2075046354662346463578776103294079195485876898855481544973350414455412645472311233878957755131935724129485281444638166701) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-2075046354662346463578776103294079195485876898855481544973350414455412645472311233878957755131935724129485281444638166701 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH1)) = N3.frac (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P07AtanDown ^ 2)) * q11EdgeS003G007082P07AtanH1)) = q11EdgeS003G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P07AtanDown ^ 2) 0 5 q11EdgeS003G007082P07AtanH1 q11EdgeS003G007082P07AtanH0 q11EdgeS003G007082P07AtanH1_exact hBridge33
theorem q11EdgeS003G007082P07AtanP0_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8dd47fd160c6576e : q11EdgeS003G007082P07AtanP1 = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP1_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP1 = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dd47fd160c6576e
  have hBridge2 : q11EdgeS003G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP0 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5904939500145082097281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5904939500145082097281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP0 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 0 q11EdgeS003G007082P07AtanP0 q11EdgeS003G007082P07AtanP1 q11EdgeS003G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f5a65705606a4fe7 : q11EdgeS003G007082P07AtanP2 = N3.frac (34868310500373652013975887813951453547592961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP2_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP2 = N3.frac (34868310500373652013975887813951453547592961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a65705606a4fe7
  have hBridge2 : q11EdgeS003G007082P07AtanP1 = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8dd47fd160c6576e
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5904939500145082097281 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (34868310500373652013975887813951453547592961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP1 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (34868310500373652013975887813951453547592961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34868310500373652013975887813951453547592961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (34868310500373652013975887813951453547592961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP1 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 1 q11EdgeS003G007082P07AtanP1 q11EdgeS003G007082P07AtanP2 q11EdgeS003G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d88c9b97f3acfe04 : q11EdgeS003G007082P07AtanP3 = N3.frac (205895263976979910152620095968511480463008852543462734531192839041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP3_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP3 = N3.frac (205895263976979910152620095968511480463008852543462734531192839041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88c9b97f3acfe04
  have hBridge2 : q11EdgeS003G007082P07AtanP2 = N3.frac (34868310500373652013975887813951453547592961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f5a65705606a4fe7
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34868310500373652013975887813951453547592961 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (205895263976979910152620095968511480463008852543462734531192839041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP2 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (205895263976979910152620095968511480463008852543462734531192839041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205895263976979910152620095968511480463008852543462734531192839041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (205895263976979910152620095968511480463008852543462734531192839041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP2 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 2 q11EdgeS003G007082P07AtanP2 q11EdgeS003G007082P07AtanP3 q11EdgeS003G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_43c8a2d0406587d3 : q11EdgeS003G007082P07AtanP4 = N3.frac (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP4_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP4 = N3.frac (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43c8a2d0406587d3
  have hBridge2 : q11EdgeS003G007082P07AtanP3 = N3.frac (205895263976979910152620095968511480463008852543462734531192839041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d88c9b97f3acfe04
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205895263976979910152620095968511480463008852543462734531192839041 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP3 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP3 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 3 q11EdgeS003G007082P07AtanP3 q11EdgeS003G007082P07AtanP4 q11EdgeS003G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_008f96e1fdfecbd1 : q11EdgeS003G007082P07AtanP5 = N3.frac (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP5_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP5 = N3.frac (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_008f96e1fdfecbd1
  have hBridge2 : q11EdgeS003G007082P07AtanP4 = N3.frac (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_43c8a2d0406587d3
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1215799077150467478884662807447599265509838400754868149177929422102195816902716936747521 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP4 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP4 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 4 q11EdgeS003G007082P07AtanP4 q11EdgeS003G007082P07AtanP5 q11EdgeS003G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b004af249fda39e : q11EdgeS003G007082P07AtanP6 = N3.frac (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanP6_exact : (q11EdgeS003G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P07AtanP6 = N3.frac (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b004af249fda39e
  have hBridge2 : q11EdgeS003G007082P07AtanP5 = N3.frac (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_008f96e1fdfecbd1
  have hBridge3 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-76843604159 : Int) * (-76843604159 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5904939500145082097281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P07AtanDown ^ 2) = (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanDown) := pow_two q11EdgeS003G007082P07AtanDown
  have hBridge10 : (q11EdgeS003G007082P07AtanDown ^ 2) = N3.frac (5904939500145082097281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7179219994905733539516755502924394545889027579182853274293555217436789892559203782151029522709910165457590401 : Int) * (5904939500145082097281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P07AtanP5 * (q11EdgeS003G007082P07AtanDown ^ 2)) = N3.frac (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P07AtanP5 * (q11EdgeS003G007082P07AtanDown ^ 2)) = q11EdgeS003G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P07AtanDown ^ 2) 5 q11EdgeS003G007082P07AtanP5 q11EdgeS003G007082P07AtanP6 q11EdgeS003G007082P07AtanP5_exact hBridge19
def q11EdgeS003G007082P07AtanSeries : QI := ⟨((-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953 : Rat) / (6435 * 2 ^ 520)), ((-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G007082P07AtanShifted : QI := ⟨((369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807 : Rat) / (613689422607421875 * 2 ^ 520)), ((369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G007082P07AtanPositive : QI := ⟨((2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Rat) / (613689422607421875 * 2 ^ 520)), ((2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G007082P07AtanValue : QI := ⟨((767235397055 : Rat) / 549755813888), ((11988053079 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_7f5b0ecab461b64b : q11EdgeS003G007082P07AtanSeries.lo = N3.frac (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_689a9f7c6f6a5716 : q11EdgeS003G007082P07AtanSeries.hi = N3.frac (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanSeries_exact : atser q11EdgeS003G007082P07AtanRatio = q11EdgeS003G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P07AtanRatio q11EdgeS003G007082P07AtanDown q11EdgeS003G007082P07AtanUp q11EdgeS003G007082P07AtanH0 q11EdgeS003G007082P07AtanP6 q11EdgeS003G007082P07AtanSeries
    q11EdgeS003G007082P07AtanDown_exact q11EdgeS003G007082P07AtanUp_exact q11EdgeS003G007082P07AtanH0_exact q11EdgeS003G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07AtanDown = N3.frac (-76843604159) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P07AtanUp = N3.frac (-38421802079) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G007082P07AtanH0 = N3.frac (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6bb7866a5ce1ac69
  have hBridge7 : q11EdgeS003G007082P07AtanP6 = N3.frac (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b004af249fda39e
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-76843604159 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76843604158 rfl
  have hBridge11 : q11EdgeS003G007082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (-76843604159 : Int) * (1276138643298357405416101214038196798597718490551610157306203031073165160252864080107795492118536290836642584845065371054419 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (-98063092757622274596701164376630528697584125968462912488121587475072280541700887717833102846481407039527061722396775717784230083728621 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) = N3.frac (-98063092757622274596701164376630528697584125968462912488121587475072280541700887717833102846481407039527061722396775717784230083728621) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P07AtanDown) = N3.frac (76843604159) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-76843604159) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (76843604159 : Int) * (42392859728150241047669914438865457247209450658400905739953847448101796344381107960433641135489834374110163319053428436437733799681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) = N3.frac (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat)) = N3.frac (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt33 : ((-98063092757622274596701164376630528697584125968462912488121587475072280541700887717833102846481407039527061722396775717784230083728621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) - (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat))) = N3.frac (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt38 : ((-98063092757622274596701164376630528697584125968462912488121587475072280541700887717833102846481407039527061722396775717784230083728621 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3257620132117989472347580354433575801763100833758001128608084444231006734224455103949406553402640119212592907948183277341455508153701764473279 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1541163062217399277020795974142260843933620108630020933575542832615384407430749957010376996266273231646119634003626981355246066180889689455987156094577142349743 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) + (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat))) = N3.frac (-1541163062217399277020795974142260843933620108630020933575542832615384407430749957010376996266273231646119634003626981355246066180889689455987156094577142349743) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-38421802079 : Int) * 1099511627776 - (-76843604159 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G007082P07AtanUp - q11EdgeS003G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt48 : ((-1541163062217399277020795974142260843933620108630020933575542832615384407430749957010376996266273231646119634003626981355246066180889689455987156094577142349743 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) + (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P07AtanUp - q11EdgeS003G007082P07AtanDown)) = N3.frac (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P07AtanSeries.lo = N3.frac (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f5b0ecab461b64b
  have hBridge53 : q11EdgeS003G007082P07AtanSeries.hi = N3.frac (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_689a9f7c6f6a5716
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt56 : (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) - (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat))) = q11EdgeS003G007082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt60 : (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P07AtanDown * q11EdgeS003G007082P07AtanH0) + (((-q11EdgeS003G007082P07AtanDown) * q11EdgeS003G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P07AtanUp - q11EdgeS003G007082P07AtanDown)) = q11EdgeS003G007082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0ac686d778e5aff7 : q11EdgeS003G007082P07AtanShifted.lo = N3.frac (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_50a869f0a8624795 : q11EdgeS003G007082P07AtanShifted.hi = N3.frac (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanShifted_exact : atanS q11EdgeS003G007082P07AtanReduced = q11EdgeS003G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P07AtanReduced q11EdgeS003G007082P07AtanRatio q11EdgeS003G007082P07AtanIndex q11EdgeS003G007082P07AtanSeries q11EdgeS003G007082P07AtanShifted
    q11EdgeS003G007082P07AtanIndex_exact q11EdgeS003G007082P07AtanRatio_exact q11EdgeS003G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P07AtanSeries.lo = N3.frac (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f5b0ecab461b64b
  have hBridge9 : q11EdgeS003G007082P07AtanSeries.hi = N3.frac (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_689a9f7c6f6a5716
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1541163062217402502064726770951838468038170997870064679045368253036501729434349745707043878476826141558607502617345001822224934882334257496940228259323970895953 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P07AtanSeries.lo) = N3.frac (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (-1541163062197310825099512564133320265759901083452528704527493743259605732395560689871071804500799061872906063169213495053479814562557481732490935978631165067183 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P07AtanSeries.hi) = N3.frac (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P07AtanShifted.lo = N3.frac (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ac686d778e5aff7
  have hBridge21 : q11EdgeS003G007082P07AtanShifted.hi = N3.frac (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a869f0a8624795
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P07AtanSeries.lo) = q11EdgeS003G007082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P07AtanSeries.hi) = q11EdgeS003G007082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_7d52c468d4b1db3a : q11EdgeS003G007082P07AtanPositive.lo = N3.frac (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c28d26fc1df9368 : q11EdgeS003G007082P07AtanPositive.hi = N3.frac (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P07AtanPositive_exact : atanP q11EdgeS003G007082P07AtanMagnitude = q11EdgeS003G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P07AtanMagnitude q11EdgeS003G007082P07AtanReduced q11EdgeS003G007082P07AtanShifted q11EdgeS003G007082P07AtanPositive
    q11EdgeS003G007082P07AtanReduced_exact q11EdgeS003G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07AtanMagnitude = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (140411640543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140411640543749999999 rfl
  have hInt7 : (1 : Int) * 140411640543750000000 < (793204325586926628427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 652792685043176628426 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P07AtanShifted.lo = N3.frac (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ac686d778e5aff7
  have hBridge24 : q11EdgeS003G007082P07AtanShifted.hi = N3.frac (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_50a869f0a8624795
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (369052872220627375525504823719608475300518255091700001862699520559805483314910344885958967760228545072218301307097565405625711717486529152229539342533207868983897329173955969 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P07AtanShifted.hi) = N3.frac (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (369052872218711283891766384182421025292681107754775950590211562993227746713248431186252790586500460853133551061451282558218940812604007037865089624680521708733813990240647807 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P07AtanShifted.lo) = N3.frac (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P07AtanPositive.lo = N3.frac (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d52c468d4b1db3a
  have hBridge46 : q11EdgeS003G007082P07AtanPositive.hi = N3.frac (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c28d26fc1df9368
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P07AtanShifted.hi) = q11EdgeS003G007082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P07AtanShifted.lo) = q11EdgeS003G007082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P07AtanValue_exact : atanI q11EdgeS003G007082P07AtanArgument = q11EdgeS003G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P07AtanArgument q11EdgeS003G007082P07AtanMagnitude q11EdgeS003G007082P07AtanPositive q11EdgeS003G007082P07AtanValue
    q11EdgeS003G007082P07AtanMagnitude_exact q11EdgeS003G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07AtanArgument = N3.frac (793204325586926628427) (140411640543750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (140411640543750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140411640543749999999 rfl
  have hInt7 : (0 : Int) * 140411640543750000000 ≤ (793204325586926628427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793204325586926628427 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P07AtanPositive.lo = N3.frac (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7d52c468d4b1db3a
  have hBridge10 : q11EdgeS003G007082P07AtanPositive.hi = N3.frac (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c28d26fc1df9368
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1534470794110 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 937947585752745775634699130145790731525034572832181115620078916052869272816304835956659025703172881571388387111058960454041476120561836118702142309416201610422456737842855936 rfl
  have hInt13 : (2939714696130872185899204980261162732832257861184289506406983668964854110140047034058127596196898219425878388121167162367264176205332341620213856654411784151513948346846902911 : Int) * 1099511627776 < ((1534470794110 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1168479270428421517718788439762769322926374583796531076412419079316992825170103240110725278708546443555207194125025945240389828466715414311114765194347254389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P07AtanPositive.lo) = N3.frac (1534470794110) 1099511627776 := root129_rdn_cert (1534470794110 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1534470794112 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 938285772331509445190528292547202621399049844431787655482217398819417257519940009745705521624555829965168182854797376761591311597596003498438449635796982916188161206206332927 rfl
  have hInt17 : (2939714696132788277543475554079256019306862446370756357951728672314575407701871437734683083860558344025300059888872041840303925016395288263050462895200856563913116223299028353 : Int) * 1099511627776 ≤ (1534470794112 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1168141083849657848162959277361357433052359312196924536550280596550444840466468066321678782787163495161427398381287528932839992989681246931378457867966473083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G007082P07AtanPositive.hi) = N3.frac (1534470794112) 1099511627776 := root129_rup_cert (1534470794112 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P07AtanValue.lo = N3.frac (767235397055) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082P07AtanValue.hi = N3.frac (11988053079) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1534470794110 : Int) * 549755813888 = (767235397055 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P07AtanPositive.lo) = q11EdgeS003G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1534470794112 : Int) * 8589934592 = (11988053079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P07AtanPositive.hi) = q11EdgeS003G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P07 : EV := ⟨⟨((-175797256581 : Rat) / 274877906944), ((-703189026321 : Rat) / 1099511627776)⟩, ⟨((536953206831 : Rat) / 2199023255552), ((268476603417 : Rat) / 1099511627776)⟩, ⟨((767235397055 : Rat) / 549755813888), ((11988053079 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS003G007082P07AtU_exact : edge q11EdgeS003G007082P07U q11EdgeS003G007082Y = q11EdgeS003G007082P07 := by
  refine q11Edge082_exact q11EdgeS003G007082P07U q11EdgeS003G007082Y q11EdgeS003G007082P07LogArgument q11EdgeS003G007082P07AtanArgument q11EdgeS003G007082P07LogValue q11EdgeS003G007082P07AtanValue q11EdgeS003G007082P07
    q11EdgeS003G007082P07LogArgument_exact q11EdgeS003G007082P07AtanArgument_exact q11EdgeS003G007082P07LogValue_exact q11EdgeS003G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P07U = N3.frac (793204325586926628427) (631015271653915755625) := rfl
  have hBridge5 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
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
  have hInt17 : 0 < (631015271653915755625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 631015271653915755624 rfl
  have hInt18 : (0 : Int) * 631015271653915755625 ≤ (793204325586926628427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 793204325586926628427 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P07LogValue.lo = N3.frac (536953206831) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G007082P07LogValue.hi = N3.frac (268476603417) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (536953206831 : Int) * (2199023255552 : Int) = (536953206831 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) = N3.frac (536953206831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (268476603417 : Int) * (1099511627776 : Int) = (268476603417 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) = N3.frac (268476603417) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P07AtanValue.lo = N3.frac (767235397055) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082P07AtanValue.hi = N3.frac (11988053079) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((536953206831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1662070048721 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1662070048721) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (793204325586926628427 : Int) * (-1662070048721 : Int) * (1387617256975423488383233556480000 : Int) = (-1318361152073971088230316153591867 : Int) * 631015271653915755625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1318361152073971088230316153591867) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (767235397055 : Int) * (4336303928048198401197604864 : Int) = (1346609759796599591858203125 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.lo) = N3.frac (1346609759796599591858203125) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1387617256975423488383233556480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1318361152073971088230316153591867 : Int) * 4336303928048198401197604864 + (1346609759796599591858203125 : Int) * 1387617256975423488383233556480000) * (1387617256975423488383233556480000 : Int) = (-887446028939059218835691153591867 : Int) * 1387617256975423488383233556480000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.lo)) = N3.frac (-887446028939059218835691153591867) (1387617256975423488383233556480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((268476603417 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-831035024359 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-831035024359) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (631015271653915755625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693808628487711744191616778240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (793204325586926628427 : Int) * (-831035024359 : Int) * (693808628487711744191616778240000 : Int) = (-659180576035795737626777686853293 : Int) * 631015271653915755625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-659180576035795737626777686853293) (693808628487711744191616778240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67754748875753100018712576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (11988053079 : Int) * (67754748875753100018712576 : Int) = (21040777496849292771328125 : Int) * 1009624434646265209 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.hi) = N3.frac (21040777496849292771328125) (67754748875753100018712576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693808628487711744191616778240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67754748875753100018712576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693808628487711744191616778240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-659180576035795737626777686853293 : Int) * 67754748875753100018712576 + (21040777496849292771328125 : Int) * 693808628487711744191616778240000) * (693808628487711744191616778240000 : Int) = (-443723014468058979648377686853293 : Int) * 693808628487711744191616778240000 * 67754748875753100018712576 := rfl
  have hBridge77 : ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.hi)) = N3.frac (-443723014468058979648377686853293) (693808628487711744191616778240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1387617256975423488383233556480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-703189026324 : Int) * 1387617256975423488383233556480000 ≤ (-887446028939059218835691153591867 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 795535985675749776057946454622208 rfl
  have hInt80 : (-887446028939059218835691153591867 : Int) * 1099511627776 < ((-703189026324 : Int)+1) * 1387617256975423488383233556480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 592081271299673712325287101857791 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.lo))) = N3.frac (-703189026324) 1099511627776 := root129_rdn_cert (-703189026324 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693808628487711744191616778240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-703189026321 : Int)-1) * 693808628487711744191616778240000 < (-443723014468058979648377686853293 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627125267545934695842415097413631 rfl
  have hInt84 : (-443723014468058979648377686853293 : Int) * 1099511627776 ≤ (-703189026321 : Int) * 693808628487711744191616778240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66683360941777048349201680826368 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.hi))) = N3.frac (-703189026321) 1099511627776 := root129_rup_cert (-703189026321 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P07.g.lo = N3.frac (-175797256581) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-703189026324 : Int) * 274877906944 = (-175797256581 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.lo))) = q11EdgeS003G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P07.g.hi = N3.frac (-703189026321) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-703189026321 : Int) * 1099511627776 = (-703189026321 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P07AtanValue.hi))) = q11EdgeS003G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P07.l.lo = N3.frac (536953206831) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (536953206831 : Int) * 2199023255552 = (536953206831 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.lo) = q11EdgeS003G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P07.l.hi = N3.frac (268476603417) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (268476603417 : Int) * 1099511627776 = (268476603417 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P07LogValue.hi) = q11EdgeS003G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P07.a.lo = N3.frac (767235397055) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (767235397055 : Int) * 549755813888 = (767235397055 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082P07AtanValue.lo = q11EdgeS003G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P07.a.hi = N3.frac (11988053079) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (11988053079 : Int) * 8589934592 = (11988053079 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS003G007082P07AtanValue.hi = q11EdgeS003G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P07_exact : edge (q11EdgeS003G007082X - pinnedEdge 7) q11EdgeS003G007082Y = q11EdgeS003G007082P07 := by
  rw [q11EdgeS003G007082P07U_exact]
  exact q11EdgeS003G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
