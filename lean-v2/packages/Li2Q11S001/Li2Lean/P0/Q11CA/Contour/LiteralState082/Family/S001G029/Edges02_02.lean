/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G029.Coordinates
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
def q11EdgeS001G029082P02U : Rat := ((23806861793537309989 : Rat) / 12535586291083805000)
def q11EdgeS001G029082P02LogArgument : Rat := ((569099394319993776651781402578279180121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082P02AtanArgument : Rat := ((23806861793537309989 : Rat) / 1527326377500000000)
theorem q11EdgeS001G029082P02U_exact : q11EdgeS001G029082X - pinnedEdge 2 = q11EdgeS001G029082P02U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (16 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (23806861793537309989 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 2) = N3.frac (23806861793537309989) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P02U = N3.frac (23806861793537309989) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (23806861793537309989 : Int) * 12535586291083805000 = (23806861793537309989 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 2) = q11EdgeS001G029082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P02LogArgument_exact : q11EdgeS001G029082P02U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P02LogArgument := by
  have hBridge1 : q11EdgeS001G029082P02U = N3.frac (23806861793537309989) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23806861793537309989 : Int) * (23806861793537309989 : Int) * (157140923661208226299241533278025000000 : Int) = (566766668456586504145531402578279180121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082P02U * q11EdgeS001G029082P02U) = N3.frac (566766668456586504145531402578279180121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02U ^ 2) = (q11EdgeS001G029082P02U * q11EdgeS001G029082P02U) := pow_two q11EdgeS001G029082P02U
  have hBridge8 : (q11EdgeS001G029082P02U ^ 2) = N3.frac (566766668456586504145531402578279180121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt10 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (305465275500000 : Int) * (305465275500000 : Int) * (6285636946448329051969661331121 : Int) = (93309034536290900250000000000 : Int) * 2507117258216761 * 2507117258216761 := rfl
  have hBridge14 : (q11EdgeS001G029082Y * q11EdgeS001G029082Y) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G029082Y ^ 2) = (q11EdgeS001G029082Y * q11EdgeS001G029082Y) := pow_two q11EdgeS001G029082Y
  have hBridge16 : (q11EdgeS001G029082Y ^ 2) = N3.frac (93309034536290900250000000000) (6285636946448329051969661331121) := hBridge15.trans hBridge14
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6285636946448329051969661331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((566766668456586504145531402578279180121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P02U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P02LogArgument = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 = (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P02U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P02AtanArgument_exact : q11EdgeS001G029082P02U / q11EdgeS001G029082Y = q11EdgeS001G029082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P02U = N3.frac (23806861793537309989) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23806861793537309989 : Int) * 2507117258216761 * (1527326377500000000 : Int) = (23806861793537309989 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P02U / q11EdgeS001G029082Y) = N3.frac (23806861793537309989) (1527326377500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P02AtanArgument = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hInt10 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (23806861793537309989 : Int) * 1527326377500000000 = (23806861793537309989 : Int) * 1527326377500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P02U / q11EdgeS001G029082Y) = q11EdgeS001G029082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P02LogK : Int := 2
def q11EdgeS001G029082P02LogDown : Rat := ((995494023511 : Rat) / 1099511627776)
def q11EdgeS001G029082P02LogUp : Rat := ((124436752939 : Rat) / 137438953472)
def q11EdgeS001G029082P02LogY : Rat := ((-104017604265 : Rat) / 2095005651287)
theorem q11EdgeS001G029082P02LogK_exact : logRed q11EdgeS001G029082P02LogArgument = q11EdgeS001G029082P02LogK := by
  have hBridge1 : q11EdgeS001G029082P02LogArgument = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-69312881407923050554823774676665533719 : Int) * 569099394319993776651781402578279180121 + (251022572025012071183952990490405343128 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P02LogArgument.num = (569099394319993776651781402578279180121 : Int) ∧ q11EdgeS001G029082P02LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-69312881407923050554823774676665533719) (251022572025012071183952990490405343128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 569099394319993776651781402578279180121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (569099394319993776651781402578279180121 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 569099394319993776651781402578279180121 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (569099394319993776651781402578279180121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P02LogArgument / pow2z (2 : Int)) = N3.frac (569099394319993776651781402578279180121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (628563694644832905196966133112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628563694644832905196966133112099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (569099394319993776651781402578279180121 : Int) * 3 ≤ (4 : Int) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 806956595619350290832520324713562459637 rfl
  have hBridge42 : (q11EdgeS001G029082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (628563694644832905196966133112100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628563694644832905196966133112099999999 rfl
  have hInt45 : (2 : Int) * 628563694644832905196966133112100000000 ≤ (569099394319993776651781402578279180121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 450170793670315519561411941510637540363 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G029082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 569099394319993776651781402578279180121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G029082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G029082P02LogDown_exact : rdn (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK) = q11EdgeS001G029082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogArgument = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569099394319993776651781402578279180121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK) = N3.frac (569099394319993776651781402578279180121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995494023511 : Int) * 628563694644832905196966133112100000000 ≤ (569099394319993776651781402578279180121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187733067774915276800471597228310640896 rfl
  have hInt18 : (569099394319993776651781402578279180121 : Int) * 1099511627776 < ((995494023511 : Int)+1) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 440830626869917628396494535883789359103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK)) = N3.frac (995494023511) 1099511627776 := root129_rdn_cert (995494023511 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P02LogDown = N3.frac (995494023511) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995494023511 : Int) * 1099511627776 = (995494023511 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK)) = q11EdgeS001G029082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P02LogUp_exact : rup (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK) = q11EdgeS001G029082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogArgument = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569099394319993776651781402578279180121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (569099394319993776651781402578279180121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK) = N3.frac (569099394319993776651781402578279180121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995494023512 : Int)-1) * 628563694644832905196966133112100000000 < (569099394319993776651781402578279180121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187733067774915276800471597228310640895 rfl
  have hInt18 : (569099394319993776651781402578279180121 : Int) * 1099511627776 ≤ (995494023512 : Int) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 440830626869917628396494535883789359104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK)) = N3.frac (995494023512) 1099511627776 := root129_rup_cert (995494023512 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P02LogUp = N3.frac (124436752939) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995494023512 : Int) * 137438953472 = (124436752939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P02LogArgument / pow2z q11EdgeS001G029082P02LogK)) = q11EdgeS001G029082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P02LogY_exact : logCoordinate q11EdgeS001G029082P02LogDown = q11EdgeS001G029082P02LogY := by
  have hBridge1 : q11EdgeS001G029082P02LogDown = N3.frac (995494023511) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((995494023511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-104017604265 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P02LogDown - (1 : Rat)) = N3.frac (-104017604265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((995494023511 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2095005651287 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P02LogDown + (1 : Rat)) = N3.frac (2095005651287) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-104017604265 : Int) * 1099511627776 * (2095005651287 : Int) = (-104017604265 : Int) * 1099511627776 * (2095005651287 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P02LogDown - (1 : Rat)) / (q11EdgeS001G029082P02LogDown + (1 : Rat))) = N3.frac (-104017604265) (2095005651287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P02LogDown = ((q11EdgeS001G029082P02LogDown - (1 : Rat)) / (q11EdgeS001G029082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P02LogDown = N3.frac (-104017604265) (2095005651287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt23 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-104017604265 : Int) * 2095005651287 = (-104017604265 : Int) * 2095005651287 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P02LogDown = q11EdgeS001G029082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P02LogH0 : Rat := ((125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148 : Rat) / 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373)
def q11EdgeS001G029082P02LogH1 : Rat := ((28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597 : Rat) / 85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751)
def q11EdgeS001G029082P02LogH2 : Rat := ((6521799259355807548501027775244714339004817493081369346528731140026592118368 : Rat) / 32551568685576311559982998384929622851084574887692749676554918734504945692465)
def q11EdgeS001G029082P02LogH3 : Rat := ((212308337241918650054921056725633949645007023400471 : Rat) / 1483308619559582924272753488892372254010949586940397)
def q11EdgeS001G029082P02LogH4 : Rat := ((48376912426142408808032084 : Rat) / 434515819213522237430880531)
def q11EdgeS001G029082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P02LogP1 : Rat := ((10819661997030146190225 : Rat) / 4389048678924467044756369)
def q11EdgeS001G029082P02LogP2 : Rat := ((117065085729978371186464439551435081885550625 : Rat) / 19263748305968609406139655699900938363778566064161)
def q11EdgeS001G029082P02LogP3 : Rat := ((1266604659251723052701270958369488698229590776382358385820117640625 : Rat) / 84549529053444965090864930869947072340479415292708440718324464245467391409)
def q11EdgeS001G029082P02LogP4 : Rat := ((13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625 : Rat) / 371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921)
def q11EdgeS001G029082P02LogP5 : Rat := ((148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625 : Rat) / 1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849)
def q11EdgeS001G029082P02LogP6 : Rat := ((1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625 : Rat) / 7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281)
theorem q11EdgeS001G029082P02LogH6_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 6 0 = q11EdgeS001G029082P02LogH6 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P02LogH5_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 5 1 = q11EdgeS001G029082P02LogH5 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4389048678924467044756369 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH6)) = q11EdgeS001G029082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 5 0 q11EdgeS001G029082P02LogH6 q11EdgeS001G029082P02LogH5 q11EdgeS001G029082P02LogH6_exact hBridge32
theorem q11EdgeS001G029082P02LogH4_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 4 2 = q11EdgeS001G029082P02LogH4 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH4 = N3.frac (48376912426142408808032084) (434515819213522237430880531) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48279535468169137492320059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (1 : Int) * (48279535468169137492320059 : Int) = (10819661997030146190225 : Int) * 4389048678924467044756369 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH5) = N3.frac (10819661997030146190225) (48279535468169137492320059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48279535468169137492320059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (434515819213522237430880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48279535468169137492320059 + (10819661997030146190225 : Int) * 9) * (434515819213522237430880531 : Int) = (48376912426142408808032084 : Int) * 9 * 48279535468169137492320059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH5)) = N3.frac (48376912426142408808032084) (434515819213522237430880531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (434515819213522237430880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (434515819213522237430880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48376912426142408808032084 : Int) * 434515819213522237430880531 = (48376912426142408808032084 : Int) * 434515819213522237430880531 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH5)) = q11EdgeS001G029082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 4 1 q11EdgeS001G029082P02LogH5 q11EdgeS001G029082P02LogH4 q11EdgeS001G029082P02LogH5_exact hBridge32
theorem q11EdgeS001G029082P02LogH3_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 3 3 = q11EdgeS001G029082P02LogH3 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH3 = N3.frac (212308337241918650054921056725633949645007023400471) (1483308619559582924272753488892372254010949586940397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH4 = N3.frac (48376912426142408808032084) (434515819213522237430880531) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (434515819213522237430880531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211901231365654703467536212698910322001564226705771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (48376912426142408808032084 : Int) * (211901231365654703467536212698910322001564226705771 : Int) = (58157982323420941054977718103375377634685242100 : Int) * 4389048678924467044756369 * 434515819213522237430880531 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH4) = N3.frac (58157982323420941054977718103375377634685242100) (211901231365654703467536212698910322001564226705771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211901231365654703467536212698910322001564226705771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1483308619559582924272753488892372254010949586940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 211901231365654703467536212698910322001564226705771 + (58157982323420941054977718103375377634685242100 : Int) * 7) * (1483308619559582924272753488892372254010949586940397 : Int) = (212308337241918650054921056725633949645007023400471 : Int) * 7 * 211901231365654703467536212698910322001564226705771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH4)) = N3.frac (212308337241918650054921056725633949645007023400471) (1483308619559582924272753488892372254010949586940397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1483308619559582924272753488892372254010949586940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1483308619559582924272753488892372254010949586940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212308337241918650054921056725633949645007023400471 : Int) * 1483308619559582924272753488892372254010949586940397 = (212308337241918650054921056725633949645007023400471 : Int) * 1483308619559582924272753488892372254010949586940397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH4)) = q11EdgeS001G029082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 3 2 q11EdgeS001G029082P02LogH4 q11EdgeS001G029082P02LogH3 q11EdgeS001G029082P02LogH4_exact hBridge32
theorem q11EdgeS001G029082P02LogH2_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 2 4 = q11EdgeS001G029082P02LogH2 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH2 = N3.frac (6521799259355807548501027775244714339004817493081369346528731140026592118368) (32551568685576311559982998384929622851084574887692749676554918734504945692465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH3 = N3.frac (212308337241918650054921056725633949645007023400471) (1483308619559582924272753488892372254010949586940397) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1483308619559582924272753488892372254010949586940397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6510313737115262311996599676985924570216914977538549935310983746900989138493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (212308337241918650054921056725633949645007023400471 : Int) * (6510313737115262311996599676985924570216914977538549935310983746900989138493 : Int) = (2297104448109047300885619651757953757580503108563882243549478625120595975 : Int) * 4389048678924467044756369 * 1483308619559582924272753488892372254010949586940397 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH3) = N3.frac (2297104448109047300885619651757953757580503108563882243549478625120595975) (6510313737115262311996599676985924570216914977538549935310983746900989138493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6510313737115262311996599676985924570216914977538549935310983746900989138493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32551568685576311559982998384929622851084574887692749676554918734504945692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6510313737115262311996599676985924570216914977538549935310983746900989138493 + (2297104448109047300885619651757953757580503108563882243549478625120595975 : Int) * 5) * (32551568685576311559982998384929622851084574887692749676554918734504945692465 : Int) = (6521799259355807548501027775244714339004817493081369346528731140026592118368 : Int) * 5 * 6510313737115262311996599676985924570216914977538549935310983746900989138493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH3)) = N3.frac (6521799259355807548501027775244714339004817493081369346528731140026592118368) (32551568685576311559982998384929622851084574887692749676554918734504945692465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32551568685576311559982998384929622851084574887692749676554918734504945692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32551568685576311559982998384929622851084574887692749676554918734504945692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6521799259355807548501027775244714339004817493081369346528731140026592118368 : Int) * 32551568685576311559982998384929622851084574887692749676554918734504945692465 = (6521799259355807548501027775244714339004817493081369346528731140026592118368 : Int) * 32551568685576311559982998384929622851084574887692749676554918734504945692465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH3)) = q11EdgeS001G029082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 2 3 q11EdgeS001G029082P02LogH3 q11EdgeS001G029082P02LogH2 q11EdgeS001G029082P02LogH3_exact hBridge32
theorem q11EdgeS001G029082P02LogH1_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 1 5 = q11EdgeS001G029082P02LogH1 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH1 = N3.frac (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597) (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH2 = N3.frac (6521799259355807548501027775244714339004817493081369346528731140026592118368) (32551568685576311559982998384929622851084574887692749676554918734504945692465) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32551568685576311559982998384929622851084574887692749676554918734504945692465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (6521799259355807548501027775244714339004817493081369346528731140026592118368 : Int) * (28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917 : Int) = (14112732719742277006968821764114459201154386866840545342539094953220028676980219603690961488910560 : Int) * 4389048678924467044756369 * 32551568685576311559982998384929622851084574887692749676554918734504945692465 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH2) = N3.frac (14112732719742277006968821764114459201154386866840545342539094953220028676980219603690961488910560) (28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917 + (14112732719742277006968821764114459201154386866840545342539094953220028676980219603690961488910560 : Int) * 3) * (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 : Int) = (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597 : Int) * 3 * 28574083907269552085079638480654535340615357473521540896948446152604464816445895617452484578384811917 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH2)) = N3.frac (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597) (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597 : Int) * 85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 = (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597 : Int) * 85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH2)) = q11EdgeS001G029082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 1 4 q11EdgeS001G029082P02LogH2 q11EdgeS001G029082P02LogH1 q11EdgeS001G029082P02LogH2_exact hBridge32
theorem q11EdgeS001G029082P02LogH0_exact : hsum (q11EdgeS001G029082P02LogY ^ 2) 0 6 = q11EdgeS001G029082P02LogH0 := by
  have hBridge1 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt2 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge6 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge8 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P02LogH0 = N3.frac (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148) (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P02LogH1 = N3.frac (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597) (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751) := rfl
  have hInt19 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (10819661997030146190225 : Int) * (28616422105428778916100544945946878718218820634122062532976063437464124902476836276263557462851543597 : Int) * (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) = (103206671581693720910999022852348699730482307364584783395770023902660073333982472510667677372293669121586641404403347579775 : Int) * 4389048678924467044756369 * 85722251721808656255238915441963606021846072420564622690845338457813394449337686852357453735154435751 := rfl
  have hBridge23 : ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH1) = N3.frac (103206671581693720910999022852348699730482307364584783395770023902660073333982472510667677372293669121586641404403347579775) (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 + (103206671581693720910999022852348699730482307364584783395770023902660073333982472510667677372293669121586641404403347579775 : Int) * 1) * (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) = (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148 : Int) * 1 * 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH1)) = N3.frac (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148) (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148 : Int) * 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 = (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148 : Int) * 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P02LogY ^ 2) * q11EdgeS001G029082P02LogH1)) = q11EdgeS001G029082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 0 5 q11EdgeS001G029082P02LogH1 q11EdgeS001G029082P02LogH0 q11EdgeS001G029082P02LogH1_exact hBridge32
theorem q11EdgeS001G029082P02LogP0_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P02LogP0 := by
  have hBridge1 : q11EdgeS001G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P02LogP1_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P02LogP1 := by
  have hBridge1 : q11EdgeS001G029082P02LogP1 = N3.frac (10819661997030146190225) (4389048678924467044756369) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (10819661997030146190225 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 1 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP0 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10819661997030146190225 : Int) * 4389048678924467044756369 = (10819661997030146190225 : Int) * 4389048678924467044756369 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP0 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 0 q11EdgeS001G029082P02LogP0 q11EdgeS001G029082P02LogP1 q11EdgeS001G029082P02LogP0_exact hBridge19
theorem q11EdgeS001G029082P02LogP2_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P02LogP2 := by
  have hBridge1 : q11EdgeS001G029082P02LogP2 = N3.frac (117065085729978371186464439551435081885550625) (19263748305968609406139655699900938363778566064161) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP1 = N3.frac (10819661997030146190225) (4389048678924467044756369) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19263748305968609406139655699900938363778566064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10819661997030146190225 : Int) * (10819661997030146190225 : Int) * (19263748305968609406139655699900938363778566064161 : Int) = (117065085729978371186464439551435081885550625 : Int) * 4389048678924467044756369 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP1 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (117065085729978371186464439551435081885550625) (19263748305968609406139655699900938363778566064161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19263748305968609406139655699900938363778566064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19263748305968609406139655699900938363778566064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (117065085729978371186464439551435081885550625 : Int) * 19263748305968609406139655699900938363778566064161 = (117065085729978371186464439551435081885550625 : Int) * 19263748305968609406139655699900938363778566064161 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP1 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 1 q11EdgeS001G029082P02LogP1 q11EdgeS001G029082P02LogP2 q11EdgeS001G029082P02LogP1_exact hBridge19
theorem q11EdgeS001G029082P02LogP3_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P02LogP3 := by
  have hBridge1 : q11EdgeS001G029082P02LogP3 = N3.frac (1266604659251723052701270958369488698229590776382358385820117640625) (84549529053444965090864930869947072340479415292708440718324464245467391409) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP2 = N3.frac (117065085729978371186464439551435081885550625) (19263748305968609406139655699900938363778566064161) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (19263748305968609406139655699900938363778566064161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84549529053444965090864930869947072340479415292708440718324464245467391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (117065085729978371186464439551435081885550625 : Int) * (10819661997030146190225 : Int) * (84549529053444965090864930869947072340479415292708440718324464245467391409 : Int) = (1266604659251723052701270958369488698229590776382358385820117640625 : Int) * 19263748305968609406139655699900938363778566064161 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP2 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (1266604659251723052701270958369488698229590776382358385820117640625) (84549529053444965090864930869947072340479415292708440718324464245467391409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84549529053444965090864930869947072340479415292708440718324464245467391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84549529053444965090864930869947072340479415292708440718324464245467391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1266604659251723052701270958369488698229590776382358385820117640625 : Int) * 84549529053444965090864930869947072340479415292708440718324464245467391409 = (1266604659251723052701270958369488698229590776382358385820117640625 : Int) * 84549529053444965090864930869947072340479415292708440718324464245467391409 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP2 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 2 q11EdgeS001G029082P02LogP2 q11EdgeS001G029082P02LogP3 q11EdgeS001G029082P02LogP2_exact hBridge19
theorem q11EdgeS001G029082P02LogP4_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P02LogP4 := by
  have hBridge1 : q11EdgeS001G029082P02LogP4 = N3.frac (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625) (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP3 = N3.frac (1266604659251723052701270958369488698229590776382358385820117640625) (84549529053444965090864930869947072340479415292708440718324464245467391409) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (84549529053444965090864930869947072340479415292708440718324464245467391409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1266604659251723052701270958369488698229590776382358385820117640625 : Int) * (10819661997030146190225 : Int) * (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 : Int) = (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625 : Int) * 84549529053444965090864930869947072340479415292708440718324464245467391409 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP3 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625) (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625 : Int) * 371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 = (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625 : Int) * 371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP3 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 3 q11EdgeS001G029082P02LogP3 q11EdgeS001G029082P02LogP4 q11EdgeS001G029082P02LogP3_exact hBridge19
theorem q11EdgeS001G029082P02LogP5_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P02LogP5 := by
  have hBridge1 : q11EdgeS001G029082P02LogP5 = N3.frac (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625) (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP4 = N3.frac (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625) (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13704234296967185675078443331175876166965979166218745032560918527572673037151159437890625 : Int) * (10819661997030146190225 : Int) * (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 : Int) = (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625 : Int) * 371091998795708468637397902346162796631368278876903128531798001981876166447349293733149150368633921 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP4 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625) (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625 : Int) * 1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 = (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625 : Int) * 1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP4 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 4 q11EdgeS001G029082P02LogP4 q11EdgeS001G029082P02LogP5 q11EdgeS001G029082P02LogP4_exact hBridge19
theorem q11EdgeS001G029082P02LogP6_exact : (q11EdgeS001G029082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P02LogP6 := by
  have hBridge1 : q11EdgeS001G029082P02LogP6 = N3.frac (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625) (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281) := rfl
  have hBridge2 : q11EdgeS001G029082P02LogP5 = N3.frac (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625) (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849) := rfl
  have hBridge3 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hInt4 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge8 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge10 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge9.trans hBridge8
  have hInt11 : (1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148275183021293001658693365224185522481358342212491102086880114961903602384603901623522764499572079853994140625 : Int) * (10819661997030146190225 : Int) * (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 : Int) = (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625 : Int) * 1628740847073744169805778376576492086276247597080045999790521770395582669627205098394374640554863181435057238980172794192849 * 4389048678924467044756369 := rfl
  have hBridge15 : (q11EdgeS001G029082P02LogP5 * (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625) (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625 : Int) * 7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 = (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625 : Int) * 7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 := rfl
  have hBridge19 : (q11EdgeS001G029082P02LogP5 * (q11EdgeS001G029082P02LogY ^ 2)) = q11EdgeS001G029082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02LogY ^ 2) 5 q11EdgeS001G029082P02LogP5 q11EdgeS001G029082P02LogP6 q11EdgeS001G029082P02LogP5_exact hBridge19
def q11EdgeS001G029082P02LogPositive : QI := ⟨((353743703273 : Rat) / 274877906944), ((707487406547 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082P02LogPositive_exact : logPos q11EdgeS001G029082P02LogArgument q11EdgeS001G029082P02LogK = q11EdgeS001G029082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P02LogArgument q11EdgeS001G029082P02LogK q11EdgeS001G029082P02LogDown q11EdgeS001G029082P02LogUp q11EdgeS001G029082P02LogY q11EdgeS001G029082P02LogH0 q11EdgeS001G029082P02LogP6 q11EdgeS001G029082P02LogPositive
    q11EdgeS001G029082P02LogDown_exact q11EdgeS001G029082P02LogUp_exact q11EdgeS001G029082P02LogY_exact q11EdgeS001G029082P02LogH0_exact q11EdgeS001G029082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02LogDown = N3.frac (995494023511) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P02LogUp = N3.frac (124436752939) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G029082P02LogY = N3.frac (-104017604265) (2095005651287) := rfl
  have hBridge7 : q11EdgeS001G029082P02LogH0 = N3.frac (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148) (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373) := rfl
  have hBridge8 : q11EdgeS001G029082P02LogP6 = N3.frac (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625) (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (995494023511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 995494023510 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2095005651287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2095005651286 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-104017604265 : Int) * 1 < (0 : Int) * 2095005651287 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104017604264 rfl
  have hBridge16 : q11EdgeS001G029082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G029082P02LogY) = N3.frac (104017604265) (2095005651287) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-104017604265) (2095005651287))
  have hInt18 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-104017604265 : Int) * (125516251896259994795955934019242239343001547282528126767265946344362525634628775048877515000096758639620994042877708500429148 : Int) * (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) = (-13055899818571227972236703767191990147152748542516696838809222962858624605158733903215847387736666076885316307937975924587665699335116220 : Int) * 2095005651287 * 125413045224678301075044934996389890643271064975163541983870176320459865561294792576366847322724464970499407401473305152849373 := rfl
  have hBridge22 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0) = N3.frac (-13055899818571227972236703767191990147152748542516696838809222962858624605158733903215847387736666076885316307937975924587665699335116220) (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13055899818571227972236703767191990147152748542516696838809222962858624605158733903215847387736666076885316307937975924587665699335116220 : Int) * (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) = (-26111799637142455944473407534383980294305497085033393677618445925717249210317467806431694775473332153770632615875951849175331398670232440 : Int) * 1 * 262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) = N3.frac (-26111799637142455944473407534383980294305497085033393677618445925717249210317467806431694775473332153770632615875951849175331398670232440) (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14976405297238259738437246801257640324596800520512514687023265886581258655821879119688562390932629286017780275331324577250323331861105983175785751501434253446647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104017604265 : Int) * (1604287362838173463721629157445625693582135692706824918550792576282930491920508826919554889150020658751731688831363725714316650390625 : Int) * (14976405297238259738437246801257640324596800520512514687023265886581258655821879119688562390932629286017780275331324577250323331861105983175785751501434253446647 : Int) = (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 2095005651287 * 7148622863159334254564508508906941551032841722566832881849150128851157246277803472142917286301683596198183755267801823933344706950499797139207005281 := rfl
  have hBridge32 : ((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) = N3.frac (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625) (14976405297238259738437246801257640324596800520512514687023265886581258655821879119688562390932629286017780275331324577250323331861105983175785751501434253446647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2095005651287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-104017604265 : Int) * (-104017604265 : Int) * (4389048678924467044756369 : Int) = (10819661997030146190225 : Int) * 2095005651287 * 2095005651287 := rfl
  have hBridge37 : (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) = N3.frac (10819661997030146190225) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G029082P02LogY ^ 2) = (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogY) := pow_two q11EdgeS001G029082P02LogY
  have hBridge39 : (q11EdgeS001G029082P02LogY ^ 2) = N3.frac (10819661997030146190225) (4389048678924467044756369) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4389048678924467044756369 - (10819661997030146190225 : Int) * 1) * (4389048678924467044756369 : Int) = (4378229016927436898566144 : Int) * 1 * 4389048678924467044756369 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2)) = N3.frac (4378229016927436898566144) (4389048678924467044756369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14976405297238259738437246801257640324596800520512514687023265886581258655821879119688562390932629286017780275331324577250323331861105983175785751501434253446647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4389048678924467044756369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14939486216339307973406130727494937276600412257464135281901890790163737882230069085874774091777620544373906034084263316102193798325550787263898842336439903977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4378229016927436898566144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 4389048678924467044756369 * (14939486216339307973406130727494937276600412257464135281901890790163737882230069085874774091777620544373906034084263316102193798325550787263898842336439903977472 : Int) = (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 14976405297238259738437246801257640324596800520512514687023265886581258655821879119688562390932629286017780275331324577250323331861105983175785751501434253446647 * (4378229016927436898566144 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))) = N3.frac (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625) (14939486216339307973406130727494937276600412257464135281901890790163737882230069085874774091777620544373906034084263316102193798325550787263898842336439903977472) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14939486216339307973406130727494937276600412257464135281901890790163737882230069085874774091777620544373906034084263316102193798325550787263898842336439903977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * (7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 : Int) = (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 1 * 14939486216339307973406130727494937276600412257464135281901890790163737882230069085874774091777620544373906034084263316102193798325550787263898842336439903977472 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2)))) = N3.frac (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625) (7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G029082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G029082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G029082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G029082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((124436752939 : Int) * 1099511627776 - (995494023511 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995494023511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (995494023511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (995494023511 : Int) = (1 : Int) * 1099511627776 * (995494023511 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) / q11EdgeS001G029082P02LogDown) = N3.frac (1) (995494023511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-26111799637142455944473407534383980294305497085033393677618445925717249210317467806431694775473332153770632615875951849175331398670232440 : Int) * 7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 - (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051) * (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) = (-57161719427766222055831419361426491088951901543457679550856405292929725394936654448444103779158956646286545910008086252296263792986692094578481242124612130458805 : Int) * 262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 * 7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) = N3.frac (-57161719427766222055831419361426491088951901543457679550856405292929725394936654448444103779158956646286545910008086252296263792986692094578481242124612130458805) (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G029082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-57161719427766222055831419361426491088951901543457679550856405292929725394936654448444103779158956646286545910008086252296263792986692094578481242124612130458805 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) * (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Int) = (352951770931341660815317577799179882134773157023889114947698533813874752607287162638984913599682342440050780233245065587951911229106860063261795950853712844927285195036197785799 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogK : Rat) * L2.lo)) = N3.frac (352951770931341660815317577799179882134773157023889114947698533813874752607287162638984913599682342440050780233245065587951911229106860063261795950853712844927285195036197785799) (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-26111799637142455944473407534383980294305497085033393677618445925717249210317467806431694775473332153770632615875951849175331398670232440 : Int) * 7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 + (166874128035041594584820755820264471650342740757510161042457199501897688583089266995957639449552791098612235692320912341627793785232388916015625 : Int) * 262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051) * (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) = (-57161719427766196357215701965020925026555505222729045398074328636364924856527931156200061983411839268810070678878257066011967175566191483898238316336719064052555 : Int) * 262741038490813149388781186304902381840888804862374590753255706791100545873584858740452999659579260010769728244771129945089693765674593051 * 7469743108169653986703065363747468638300206128732067640950945395081868941115034542937387045888810272186953017042131658051096899162775393631949421168219951988736 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) = N3.frac (-57161719427766196357215701965020925026555505222729045398074328636364924856527931156200061983411839268810070678878257066011967175566191483898238316336719064052555) (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995494023511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-57161719427766196357215701965020925026555505222729045398074328636364924856527931156200061983411839268810070678878257066011967175566191483898238316336719064052555 : Int) * 995494023511 + (1 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) * (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) = (-57161719427188422703386520692408277303301930149715735091536639216493376816237042478632167087503474271299418746786795131625740238673198710517001854496256287683403 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 * 995494023511 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) / q11EdgeS001G029082P02LogDown)) = N3.frac (-57161719427188422703386520692408277303301930149715735091536639216493376816237042478632167087503474271299418746786795131625740238673198710517001854496256287683403) (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G029082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-57161719427188422703386520692408277303301930149715735091536639216493376816237042478632167087503474271299418746786795131625740238673198710517001854496256287683403 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672) * (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Int) = (352951770931617177017097534191313757266190547589646415624815880491779399955407879478133694664949522737234525030135404439207001141015001037021136384975523402004083734607914987321 : Int) * 575170219329063356976136033008555085149115871912369208353222795421303908465857659806178802533438390958395382312244137669934461235533705309660105429952936303132672 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) / q11EdgeS001G029082P02LogDown)) + ((q11EdgeS001G029082P02LogK : Rat) * L2.hi)) = N3.frac (352951770931617177017097534191313757266190547589646415624815880491779399955407879478133694664949522737234525030135404439207001141015001037021136384975523402004083734607914987321) (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414974813092 : Int) * 274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 ≤ (352951770931341660815317577799179882134773157023889114947698533813874752607287162638984913599682342440050780233245065587951911229106860063261795950853712844927285195036197785799 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 191296194282645909440383168710954422193813824082402300899470911027973221062888909341633827770724330402263019496335177981507314640053093191744894334256808638835462705745466753024 rfl
  have hInt115 : (352951770931341660815317577799179882134773157023889114947698533813874752607287162638984913599682342440050780233245065587951911229106860063261795950853712844927285195036197785799 : Int) * 1099511627776 < ((1414974813092 : Int)+1) * 274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82966338585292779303273005476016806000001346163898018940589702328285127624215153600002640417293701175035804009182847259359566365965404899790724175967026497164537294254533246975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogK : Rat) * L2.lo))) = N3.frac (1414974813092) 1099511627776 := root129_rdn_cert (1414974813092 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414974813094 : Int)-1) * 274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 < (352951770931617177017097534191313757266190547589646415624815880491779399955407879478133694664949522737234525030135404439207001141015001037021136384975523402004083734607914987321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219966928912447941982140202379444213030153887489262822248455076319165978736234677718162064488880969021231169302515002387996961878248697905615694499845091990153792842739111428095 rfl
  have hInt119 : (352951770931617177017097534191313757266190547589646415624815880491779399955407879478133694664949522737234525030135404439207001141015001037021136384975523402004083734607914987321 : Int) * 1099511627776 ≤ (1414974813094 : Int) * 274262532867938688743656174186971228193815170246300319840060613356258348687104062941636468188018031577298823505518025240866881006018498091535618510223835136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54295603955490746761515971807527015163661282757037497591605537037092369950869385223474403699137062556067654203003022852869919127769800185919924010378743145846207157260888571904 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) / q11EdgeS001G029082P02LogDown)) + ((q11EdgeS001G029082P02LogK : Rat) * L2.hi))) = N3.frac (1414974813094) 1099511627776 := root129_rup_cert (1414974813094 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G029082P02LogPositive.lo = N3.frac (353743703273) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G029082P02LogPositive.hi = N3.frac (707487406547) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414974813092 : Int) * 274877906944 = (353743703273 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogK : Rat) * L2.lo))) = q11EdgeS001G029082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414974813094 : Int) * 549755813888 = (707487406547 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G029082P02LogY * q11EdgeS001G029082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G029082P02LogY) * q11EdgeS001G029082P02LogP6) / ((1 : Rat) - (q11EdgeS001G029082P02LogY ^ 2))))) + ((q11EdgeS001G029082P02LogUp - q11EdgeS001G029082P02LogDown) / q11EdgeS001G029082P02LogDown)) + ((q11EdgeS001G029082P02LogK : Rat) * L2.hi))) = q11EdgeS001G029082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G029082P02LogValue : QI := ⟨((353743703273 : Rat) / 274877906944), ((707487406547 : Rat) / 549755813888)⟩
theorem q11EdgeS001G029082P02LogValue_exact : logI q11EdgeS001G029082P02LogArgument = q11EdgeS001G029082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P02LogArgument q11EdgeS001G029082P02LogK q11EdgeS001G029082P02LogPositive q11EdgeS001G029082P02LogValue q11EdgeS001G029082P02LogK_exact q11EdgeS001G029082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02LogArgument = N3.frac (569099394319993776651781402578279180121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (569099394319993776651781402578279180121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 569099394319993776651781402578279180120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P02LogPositive.lo = N3.frac (353743703273) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G029082P02LogPositive.hi = N3.frac (707487406547) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G029082P02LogValue.lo = N3.frac (353743703273) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G029082P02LogValue.hi = N3.frac (707487406547) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (353743703273 : Int) * 274877906944 = (353743703273 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G029082P02LogPositive.lo = q11EdgeS001G029082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (707487406547 : Int) * 549755813888 = (707487406547 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G029082P02LogPositive.hi = q11EdgeS001G029082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P02AtanMagnitude : Rat := ((23806861793537309989 : Rat) / 1527326377500000000)
def q11EdgeS001G029082P02AtanReduced : Rat := ((1527326377500000000 : Rat) / 23806861793537309989)
def q11EdgeS001G029082P02AtanRatio : Rat := ((1527326377500000000 : Rat) / 23806861793537309989)
def q11EdgeS001G029082P02AtanDown : Rat := ((70539037275 : Rat) / 1099511627776)
def q11EdgeS001G029082P02AtanUp : Rat := ((17634759319 : Rat) / 274877906944)
def q11EdgeS001G029082P02AtanIndex : Nat := 0
theorem q11EdgeS001G029082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P02AtanArgument = q11EdgeS001G029082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P02AtanArgument = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (0 : Int) * 1527326377500000000 ≤ (23806861793537309989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23806861793537309989 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P02AtanMagnitude = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23806861793537309989 : Int) * 1527326377500000000 = (23806861793537309989 : Int) * 1527326377500000000 := rfl
  have hBridge11 : q11EdgeS001G029082P02AtanArgument = q11EdgeS001G029082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P02AtanMagnitude = q11EdgeS001G029082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P02AtanMagnitude = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt5 : (1 : Int) * 1527326377500000000 < (23806861793537309989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22279535416037309988 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1527326377500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1527326377500000000 * (23806861793537309989 : Int) = (1527326377500000000 : Int) * 1 * (23806861793537309989 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P02AtanMagnitude) = N3.frac (1527326377500000000) (23806861793537309989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P02AtanReduced = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hInt14 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1527326377500000000 : Int) * 23806861793537309989 = (1527326377500000000 : Int) * 23806861793537309989 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P02AtanMagnitude) = q11EdgeS001G029082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P02AtanIndex_exact : atIdx q11EdgeS001G029082P02AtanReduced = q11EdgeS001G029082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P02AtanReduced = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (23806861793537309989 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23806861793537309988 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1527326377500000000 : Int) * 8 < (1 : Int) * 23806861793537309989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11588250773537309988 rfl
  have hBridge13 : q11EdgeS001G029082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P02AtanIndex]
theorem q11EdgeS001G029082P02AtanRatio_exact : (q11EdgeS001G029082P02AtanReduced - (q11EdgeS001G029082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P02AtanReduced * ((q11EdgeS001G029082P02AtanIndex : Rat) / 4)) = q11EdgeS001G029082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P02AtanReduced = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1527326377500000000 : Int) * 1 - (0 : Int) * 23806861793537309989) * (23806861793537309989 : Int) = (1527326377500000000 : Int) * 23806861793537309989 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P02AtanReduced - ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1527326377500000000) (23806861793537309989) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1527326377500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 23806861793537309989 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P02AtanReduced * ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P02AtanReduced * ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1527326377500000000 : Int) * 1 * (23806861793537309989 : Int) = (1527326377500000000 : Int) * 23806861793537309989 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P02AtanReduced - ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P02AtanReduced * ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1527326377500000000) (23806861793537309989) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P02AtanRatio = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hInt35 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23806861793537309989 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1527326377500000000 : Int) * 23806861793537309989 = (1527326377500000000 : Int) * 23806861793537309989 := rfl
  have hBridge38 : ((q11EdgeS001G029082P02AtanReduced - ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P02AtanReduced * ((q11EdgeS001G029082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P02AtanDown_exact : rdn q11EdgeS001G029082P02AtanRatio = q11EdgeS001G029082P02AtanDown := by
  have hBridge1 : q11EdgeS001G029082P02AtanRatio = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hInt2 : 0 < (23806861793537309989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70539037275 : Int) * 23806861793537309989 ≤ (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15144798022699160025 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 < ((70539037275 : Int)+1) * 23806861793537309989 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8662063770838149963 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P02AtanRatio) = N3.frac (70539037275) 1099511627776 := root129_rdn_cert (70539037275 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70539037275 : Int) * 1099511627776 = (70539037275 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P02AtanRatio) = q11EdgeS001G029082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P02AtanUp_exact : rup q11EdgeS001G029082P02AtanRatio = q11EdgeS001G029082P02AtanUp := by
  have hBridge1 : q11EdgeS001G029082P02AtanRatio = N3.frac (1527326377500000000) (23806861793537309989) := rfl
  have hInt2 : 0 < (23806861793537309989 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70539037276 : Int)-1) * 23806861793537309989 < (1527326377500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15144798022699160024 rfl
  have hInt4 : (1527326377500000000 : Int) * 1099511627776 ≤ (70539037276 : Int) * 23806861793537309989 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8662063770838149964 rfl
  have hBridge5 : (rup q11EdgeS001G029082P02AtanRatio) = N3.frac (70539037276) 1099511627776 := root129_rup_cert (70539037276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P02AtanUp = N3.frac (17634759319) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70539037276 : Int) * 274877906944 = (17634759319 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P02AtanRatio) = q11EdgeS001G029082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P02AtanH0 : Rat := ((28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511 : Rat) / (11 * 2 ^ 400))
def q11EdgeS001G029082P02AtanH1 : Rat := ((23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211 : Rat) / (33 * 2 ^ 320))
def q11EdgeS001G029082P02AtanH2 : Rat := ((19378362272955265944576400107371107877395204889117800531627147111085339411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G029082P02AtanH3 : Rat := ((16025226916344535326487137092891799204080551977111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G029082P02AtanH4 : Rat := ((13253402213743766366937311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G029082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P02AtanP1 : Rat := ((4975755779683839425625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G029082P02AtanP2 : Rat := ((24758145579057132789390905233789129906640625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G029082P02AtanP3 : Rat := ((123190485959247425900304749322824039929021985257647509873291015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G029082P02AtanP4 : Rat := ((612965772513786249075152021189112201566337492131796861363574219535335891528472900390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G029082P02AtanP5 : Rat := ((3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G029082P02AtanP6 : Rat := ((15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G029082P02AtanH6_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 6 0 = q11EdgeS001G029082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P02AtanH5_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 5 1 = q11EdgeS001G029082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4975755779683839425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH6)) = q11EdgeS001G029082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 5 0 q11EdgeS001G029082P02AtanH6 q11EdgeS001G029082P02AtanH5 q11EdgeS001G029082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_baa8dd3292948008 : q11EdgeS001G029082P02AtanH4 = N3.frac (13253402213743766366937311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanH4_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 4 2 = q11EdgeS001G029082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH4 = N3.frac (13253402213743766366937311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baa8dd3292948008
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4975755779683839425625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4975755779683839425625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH5) = N3.frac (-4975755779683839425625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4975755779683839425625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253402213743766366937311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH5)) = N3.frac (13253402213743766366937311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253402213743766366937311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253402213743766366937311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH5)) = q11EdgeS001G029082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 4 1 q11EdgeS001G029082P02AtanH5 q11EdgeS001G029082P02AtanH4 q11EdgeS001G029082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e935aa884e0996c : q11EdgeS001G029082P02AtanH3 = N3.frac (16025226916344535326487137092891799204080551977111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanH3_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 3 3 = q11EdgeS001G029082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH3 = N3.frac (16025226916344535326487137092891799204080551977111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e935aa884e0996c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH4 = N3.frac (13253402213743766366937311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_baa8dd3292948008
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4975755779683839425625 : Int) * (13253402213743766366937311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7327299185056681964770866712473430304957999375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH4) = N3.frac (-7327299185056681964770866712473430304957999375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7327299185056681964770866712473430304957999375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16025226916344535326487137092891799204080551977111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH4)) = N3.frac (16025226916344535326487137092891799204080551977111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16025226916344535326487137092891799204080551977111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16025226916344535326487137092891799204080551977111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH4)) = q11EdgeS001G029082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 3 2 q11EdgeS001G029082P02AtanH4 q11EdgeS001G029082P02AtanH3 q11EdgeS001G029082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b4a5a8835e7274fe : q11EdgeS001G029082P02AtanH2 = N3.frac (19378362272955265944576400107371107877395204889117800531627147111085339411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanH2_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 2 4 = q11EdgeS001G029082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH2 = N3.frac (19378362272955265944576400107371107877395204889117800531627147111085339411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4a5a8835e7274fe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH3 = N3.frac (16025226916344535326487137092891799204080551977111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e935aa884e0996c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4975755779683839425625 : Int) * (16025226916344535326487137092891799204080551977111 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-11391087921392336167974480160199159341423595302801601542104220626695625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH3) = N3.frac (-11391087921392336167974480160199159341423595302801601542104220626695625) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-11391087921392336167974480160199159341423595302801601542104220626695625 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19378362272955265944576400107371107877395204889117800531627147111085339411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH3)) = N3.frac (19378362272955265944576400107371107877395204889117800531627147111085339411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19378362272955265944576400107371107877395204889117800531627147111085339411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19378362272955265944576400107371107877395204889117800531627147111085339411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH3)) = q11EdgeS001G029082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 2 3 q11EdgeS001G029082P02AtanH3 q11EdgeS001G029082P02AtanH2 q11EdgeS001G029082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_36c8555bab835d86 : q11EdgeS001G029082P02AtanH1 = N3.frac (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanH1_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 1 5 = q11EdgeS001G029082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH1 = N3.frac (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36c8555bab835d86
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH2 = N3.frac (19378362272955265944576400107371107877395204889117800531627147111085339411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b4a5a8835e7274fe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4975755779683839425625 : Int) * (19378362272955265944576400107371107877395204889117800531627147111085339411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-19284399616092885611699763015225251810387292186702960007903311607955452092712336548435283161375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH2) = N3.frac (-19284399616092885611699763015225251810387292186702960007903311607955452092712336548435283161375) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-19284399616092885611699763015225251810387292186702960007903311607955452092712336548435283161375 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH2)) = N3.frac (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH2)) = q11EdgeS001G029082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 1 4 q11EdgeS001G029082P02AtanH2 q11EdgeS001G029082P02AtanH1 q11EdgeS001G029082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b96ea0da136573cc : q11EdgeS001G029082P02AtanH0 = N3.frac (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanH0_exact : hsum (-q11EdgeS001G029082P02AtanDown ^ 2) 0 6 = q11EdgeS001G029082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge8 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (-4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P02AtanH0 = N3.frac (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b96ea0da136573cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P02AtanH1 = N3.frac (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_36c8555bab835d86
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4975755779683839425625 : Int) * (23438004196281732249510139478819397505198587869363071589393747751220550627308909040607277106818211 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-38873928281300970293337461991005572734199849925562053596754330296626895130518392036887387510493121287871048727176685625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH1) = N3.frac (-38873928281300970293337461991005572734199849925562053596754330296626895130518392036887387510493121287871048727176685625) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-38873928281300970293337461991005572734199849925562053596754330296626895130518392036887387510493121287871048727176685625 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH1)) = N3.frac (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P02AtanDown ^ 2)) * q11EdgeS001G029082P02AtanH1)) = q11EdgeS001G029082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P02AtanDown ^ 2) 0 5 q11EdgeS001G029082P02AtanH1 q11EdgeS001G029082P02AtanH0 q11EdgeS001G029082P02AtanH1_exact hBridge33
theorem q11EdgeS001G029082P02AtanP0_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5a77a01c4c5880e5 : q11EdgeS001G029082P02AtanP1 = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP1_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP1 = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a77a01c4c5880e5
  have hBridge2 : q11EdgeS001G029082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP0 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4975755779683839425625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4975755779683839425625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP0 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 0 q11EdgeS001G029082P02AtanP0 q11EdgeS001G029082P02AtanP1 q11EdgeS001G029082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e5fa39429953aa14 : q11EdgeS001G029082P02AtanP2 = N3.frac (24758145579057132789390905233789129906640625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP2_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP2 = N3.frac (24758145579057132789390905233789129906640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5fa39429953aa14
  have hBridge2 : q11EdgeS001G029082P02AtanP1 = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a77a01c4c5880e5
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4975755779683839425625 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24758145579057132789390905233789129906640625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP1 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (24758145579057132789390905233789129906640625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24758145579057132789390905233789129906640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24758145579057132789390905233789129906640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP1 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 1 q11EdgeS001G029082P02AtanP1 q11EdgeS001G029082P02AtanP2 q11EdgeS001G029082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_971e5ffb9bc3cc27 : q11EdgeS001G029082P02AtanP3 = N3.frac (123190485959247425900304749322824039929021985257647509873291015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP3_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP3 = N3.frac (123190485959247425900304749322824039929021985257647509873291015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_971e5ffb9bc3cc27
  have hBridge2 : q11EdgeS001G029082P02AtanP2 = N3.frac (24758145579057132789390905233789129906640625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e5fa39429953aa14
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24758145579057132789390905233789129906640625 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (123190485959247425900304749322824039929021985257647509873291015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP2 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (123190485959247425900304749322824039929021985257647509873291015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123190485959247425900304749322824039929021985257647509873291015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (123190485959247425900304749322824039929021985257647509873291015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP2 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 2 q11EdgeS001G029082P02AtanP2 q11EdgeS001G029082P02AtanP3 q11EdgeS001G029082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c81629f7a40953a7 : q11EdgeS001G029082P02AtanP4 = N3.frac (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP4_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP4 = N3.frac (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c81629f7a40953a7
  have hBridge2 : q11EdgeS001G029082P02AtanP3 = N3.frac (123190485959247425900304749322824039929021985257647509873291015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_971e5ffb9bc3cc27
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123190485959247425900304749322824039929021985257647509873291015625 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP3 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP3 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 3 q11EdgeS001G029082P02AtanP3 q11EdgeS001G029082P02AtanP4 q11EdgeS001G029082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e335685d5b282ffb : q11EdgeS001G029082P02AtanP5 = N3.frac (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP5_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP5 = N3.frac (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e335685d5b282ffb
  have hBridge2 : q11EdgeS001G029082P02AtanP4 = N3.frac (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c81629f7a40953a7
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (612965772513786249075152021189112201566337492131796861363574219535335891528472900390625 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP4 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP4 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 4 q11EdgeS001G029082P02AtanP4 q11EdgeS001G029082P02AtanP5 q11EdgeS001G029082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_af24dd04396f1667 : q11EdgeS001G029082P02AtanP6 = N3.frac (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanP6_exact : (q11EdgeS001G029082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P02AtanP6 = N3.frac (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af24dd04396f1667
  have hBridge2 : q11EdgeS001G029082P02AtanP5 = N3.frac (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e335685d5b282ffb
  have hBridge3 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70539037275 : Int) * (70539037275 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4975755779683839425625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P02AtanDown ^ 2) = (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanDown) := pow_two q11EdgeS001G029082P02AtanDown
  have hBridge10 : (q11EdgeS001G029082P02AtanDown ^ 2) = N3.frac (4975755779683839425625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3049967985333841447810033075696830634452636945761958718538177165422406605563017927617821912708377838134765625 : Int) * (4975755779683839425625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P02AtanP5 * (q11EdgeS001G029082P02AtanDown ^ 2)) = N3.frac (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P02AtanP5 * (q11EdgeS001G029082P02AtanDown ^ 2)) = q11EdgeS001G029082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P02AtanDown ^ 2) 5 q11EdgeS001G029082P02AtanP5 q11EdgeS001G029082P02AtanP6 q11EdgeS001G029082P02AtanP5_exact hBridge19
def q11EdgeS001G029082P02AtanSeries : QI := ⟨((31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Rat) / (143 * 2 ^ 520)), ((31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS001G029082P02AtanShifted : QI := ⟨((31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Rat) / (143 * 2 ^ 520)), ((31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS001G029082P02AtanPositive : QI := ⟨((70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Rat) / (13637542724609375 * 2 ^ 520)), ((70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G029082P02AtanValue : QI := ⟨((1656666326615 : Rat) / 1099511627776), ((1656666326617 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a685760ca18d09f0 : q11EdgeS001G029082P02AtanSeries.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3c5c84f2af48b183 : q11EdgeS001G029082P02AtanSeries.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanSeries_exact : atser q11EdgeS001G029082P02AtanRatio = q11EdgeS001G029082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P02AtanRatio q11EdgeS001G029082P02AtanDown q11EdgeS001G029082P02AtanUp q11EdgeS001G029082P02AtanH0 q11EdgeS001G029082P02AtanP6 q11EdgeS001G029082P02AtanSeries
    q11EdgeS001G029082P02AtanDown_exact q11EdgeS001G029082P02AtanUp_exact q11EdgeS001G029082P02AtanH0_exact q11EdgeS001G029082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02AtanDown = N3.frac (70539037275) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G029082P02AtanUp = N3.frac (17634759319) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G029082P02AtanH0 = N3.frac (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b96ea0da136573cc
  have hBridge7 : q11EdgeS001G029082P02AtanP6 = N3.frac (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_af24dd04396f1667
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70539037275 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70539037275 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (70539037275 : Int) * (28365874730674693515921773430042125044892563871195896587540498591650496947054734748889211498571023024507063842973045741511 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (2000901494965042791818806781965846063361887611280605648215564530728519407920567635917133854743060002360587014920280420380724443822525 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) = N3.frac (2000901494965042791818806781965846063361887611280605648215564530728519407920567635917133854743060002360587014920280420380724443822525) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70539037275 : Int) * (15175895830875537183475831530124880913958717592360971237382281591036486756154909145678401194915293731114622628359854221343994140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) = N3.frac (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat)) = N3.frac (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((2000901494965042791818806781965846063361887611280605648215564530728519407920567635917133854743060002360587014920280420380724443822525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) - ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat))) = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((2000901494965042791818806781965846063361887611280605648215564530728519407920567635917133854743060002360587014920280420380724443822525 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1070493081695646613270850194365099260194670048058748805368911634574669045177454971901247147050534444966668192879434229032950103282928466796875 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (31446239236993776959272000316036195419731333258743705246633271759755176636534301431711786197290883234522058520586032819003110188754749099423154418620285152825 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) + ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat))) = N3.frac (31446239236993776959272000316036195419731333258743705246633271759755176636534301431711786197290883234522058520586032819003110188754749099423154418620285152825) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17634759319 : Int) * 1099511627776 - (70539037275 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G029082P02AtanUp - q11EdgeS001G029082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((31446239236993776959272000316036195419731333258743705246633271759755176636534301431711786197290883234522058520586032819003110188754749099423154418620285152825 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) + ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P02AtanUp - q11EdgeS001G029082P02AtanDown)) = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P02AtanSeries.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a685760ca18d09f0
  have hBridge52 : q11EdgeS001G029082P02AtanSeries.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c5c84f2af48b183
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) - ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat))) = q11EdgeS001G029082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanH0) + ((q11EdgeS001G029082P02AtanDown * q11EdgeS001G029082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P02AtanUp - q11EdgeS001G029082P02AtanDown)) = q11EdgeS001G029082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5c25a60cce463269 : q11EdgeS001G029082P02AtanShifted.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_51da65dfee753b13 : q11EdgeS001G029082P02AtanShifted.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanShifted_exact : atanS q11EdgeS001G029082P02AtanReduced = q11EdgeS001G029082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P02AtanReduced q11EdgeS001G029082P02AtanRatio q11EdgeS001G029082P02AtanIndex q11EdgeS001G029082P02AtanSeries q11EdgeS001G029082P02AtanShifted
    q11EdgeS001G029082P02AtanIndex_exact q11EdgeS001G029082P02AtanRatio_exact q11EdgeS001G029082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02AtanSeries.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a685760ca18d09f0
  have hBridge5 : q11EdgeS001G029082P02AtanSeries.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3c5c84f2af48b183
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P02AtanSeries.lo) = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P02AtanSeries.hi) = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P02AtanShifted.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c25a60cce463269
  have hBridge17 : q11EdgeS001G029082P02AtanShifted.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51da65dfee753b13
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P02AtanSeries.lo) = q11EdgeS001G029082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P02AtanSeries.hi) = q11EdgeS001G029082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_450755fb64839f64 : q11EdgeS001G029082P02AtanPositive.lo = N3.frac (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_745b130f351f7c43 : q11EdgeS001G029082P02AtanPositive.hi = N3.frac (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G029082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P02AtanPositive_exact : atanP q11EdgeS001G029082P02AtanMagnitude = q11EdgeS001G029082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P02AtanMagnitude q11EdgeS001G029082P02AtanReduced q11EdgeS001G029082P02AtanShifted q11EdgeS001G029082P02AtanPositive
    q11EdgeS001G029082P02AtanReduced_exact q11EdgeS001G029082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02AtanMagnitude = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (1 : Int) * 1527326377500000000 < (23806861793537309989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22279535416037309988 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P02AtanShifted.lo = N3.frac (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c25a60cce463269
  have hBridge24 : q11EdgeS001G029082P02AtanShifted.hi = N3.frac (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51da65dfee753b13
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (31446239237440187001967187205123763823591756040465754781034362634328036081760729590363012680968087007260137872461888070153471335828798159945292643419084647993 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P02AtanShifted.hi) = N3.frac (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (31446239236993753408424203011810703461027057226559980963892214467281458520478340788992792293281501407084823408828243552302866841201710374520882194194015621575 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P02AtanShifted.lo) = N3.frac (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P02AtanPositive.lo = N3.frac (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_450755fb64839f64
  have hBridge46 : q11EdgeS001G029082P02AtanPositive.hi = N3.frac (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745b130f351f7c43
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P02AtanShifted.hi) = q11EdgeS001G029082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P02AtanShifted.lo) = q11EdgeS001G029082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P02AtanValue_exact : atanI q11EdgeS001G029082P02AtanArgument = q11EdgeS001G029082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P02AtanArgument q11EdgeS001G029082P02AtanMagnitude q11EdgeS001G029082P02AtanPositive q11EdgeS001G029082P02AtanValue
    q11EdgeS001G029082P02AtanMagnitude_exact q11EdgeS001G029082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02AtanArgument = N3.frac (23806861793537309989) (1527326377500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1527326377500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1527326377499999999 rfl
  have hInt7 : (0 : Int) * 1527326377500000000 ≤ (23806861793537309989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23806861793537309989 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P02AtanPositive.lo = N3.frac (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_450755fb64839f64
  have hBridge10 : q11EdgeS001G029082P02AtanPositive.hi = N3.frac (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_745b130f351f7c43
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1656666326615 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 41909556087601406561046395952731095631810669031194599175601438013048962740929922052591559725175527914150988063374716979797745692547655361048246507758892469843059503964094464 rfl
  have hInt13 : (70529221114757562480749006589166518595650375084731124837848593145678484079545383568383131150638829605901201328444027770858238349645998817429686429882191785958969307530281239 : Int) * 1099511627776 < ((1656666326615 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4899929605313422180142216711903572244887312227221227314009628550725750547656924082239202595084901533106691519649392035634061076058505759614351436769184330156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P02AtanPositive.lo) = N3.frac (1656666326615) 1099511627776 := root129_rdn_cert (1656666326615 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1656666326617 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41912025830317266216472174658523392743756918708489963493763214152561680184298206856054821816107279613947108904297629908412654293907668179422520449970179538188546876477800447 rfl
  have hInt17 : (70529221114800137706197343129084440933723221339993249079898379836089842840869399136928382241237054974287386930171524349194476059258801531984728845494886309444247934459952873 : Int) * 1099511627776 ≤ (1656666326617 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4897459862597562524716438006111275132941062549925862995847852411213033104288639278775940504153149833310570678726479107019152474698492941240077494557897261811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G029082P02AtanPositive.hi) = N3.frac (1656666326617) 1099511627776 := root129_rup_cert (1656666326617 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P02AtanValue.lo = N3.frac (1656666326615) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G029082P02AtanValue.hi = N3.frac (1656666326617) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656666326615 : Int) * 1099511627776 = (1656666326615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P02AtanPositive.lo) = q11EdgeS001G029082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656666326617 : Int) * 1099511627776 = (1656666326617 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P02AtanPositive.hi) = q11EdgeS001G029082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P02 : EV := ⟨⟨((-542662793525 : Rat) / 1099511627776), ((-271331396761 : Rat) / 549755813888)⟩, ⟨((353743703273 : Rat) / 549755813888), ((707487406547 : Rat) / 1099511627776)⟩, ⟨((1656666326615 : Rat) / 1099511627776), ((1656666326617 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G029082P02AtU_exact : edge q11EdgeS001G029082P02U q11EdgeS001G029082Y = q11EdgeS001G029082P02 := by
  refine q11Edge082_exact q11EdgeS001G029082P02U q11EdgeS001G029082Y q11EdgeS001G029082P02LogArgument q11EdgeS001G029082P02AtanArgument q11EdgeS001G029082P02LogValue q11EdgeS001G029082P02AtanValue q11EdgeS001G029082P02
    q11EdgeS001G029082P02LogArgument_exact q11EdgeS001G029082P02AtanArgument_exact q11EdgeS001G029082P02LogValue_exact q11EdgeS001G029082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P02U = N3.frac (23806861793537309989) (12535586291083805000) := rfl
  have hBridge5 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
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
  have hInt17 : 0 < (12535586291083805000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12535586291083804999 rfl
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (23806861793537309989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23806861793537309989 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P02LogValue.lo = N3.frac (353743703273) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G029082P02LogValue.hi = N3.frac (707487406547) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (353743703273 : Int) * (549755813888 : Int) = (353743703273 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) = N3.frac (353743703273) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (707487406547 : Int) * (1099511627776 : Int) = (707487406547 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) = N3.frac (707487406547) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P02AtanValue.lo = N3.frac (1656666326615) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G029082P02AtanValue.hi = N3.frac (1656666326617) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((353743703273 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-196012110615 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) - (1 : Rat)) = N3.frac (-196012110615) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1378302288803606499078176768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (23806861793537309989 : Int) * (-196012110615 : Int) * (1378302288803606499078176768000 : Int) = (-933286645454170499538682486647 : Int) * 12535586291083805000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) - (1 : Rat))) = N3.frac (-933286645454170499538682486647) (1378302288803606499078176768000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (1656666326615 : Int) * (86143893050225406192386048 : Int) = (15814188620969498669765625 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.lo) = N3.frac (15814188620969498669765625) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1378302288803606499078176768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1378302288803606499078176768000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-933286645454170499538682486647 : Int) * 86143893050225406192386048 + (15814188620969498669765625 : Int) * 1378302288803606499078176768000) * (1378302288803606499078176768000 : Int) = (-680259627518658520822432486647 : Int) * 1378302288803606499078176768000 * 86143893050225406192386048 := rfl
  have hBridge57 : ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.lo)) = N3.frac (-680259627518658520822432486647) (1378302288803606499078176768000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((707487406547 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-392024221229 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) - (1 : Rat)) = N3.frac (-392024221229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (23806861793537309989 : Int) * (-392024221229 : Int) * (13783022888036064990781767680000 : Int) = (-9332866454517898133593287556481 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) - (1 : Rat))) = N3.frac (-9332866454517898133593287556481) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (1656666326617 : Int) * (86143893050225406192386048 : Int) = (15814188620988590249484375 : Int) * 2507117258216761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.hi) = N3.frac (15814188620988590249484375) (86143893050225406192386048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86143893050225406192386048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9332866454517898133593287556481 : Int) * 86143893050225406192386048 + (15814188620988590249484375 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (-6802596275159723693675787556481 : Int) * 13783022888036064990781767680000 * 86143893050225406192386048 := rfl
  have hBridge77 : ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.hi)) = N3.frac (-6802596275159723693675787556481) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1378302288803606499078176768000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-542662793525 : Int) * 1378302288803606499078176768000 ≤ (-680259627518658520822432486647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 730758843243608637529472892928 rfl
  have hInt80 : (-680259627518658520822432486647 : Int) * 1099511627776 < ((-542662793525 : Int)+1) * 1378302288803606499078176768000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 647543445559997861548703875071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.lo))) = N3.frac (-542662793525) 1099511627776 := root129_rdn_cert (-542662793525 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-542662793522 : Int)-1) * 13783022888036064990781767680000 < (-6802596275159723693675787556481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9276090242154919859604888223743 rfl
  have hInt84 : (-6802596275159723693675787556481 : Int) * 1099511627776 ≤ (-542662793522 : Int) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4506932645881145131176879456256 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.hi))) = N3.frac (-542662793522) 1099511627776 := root129_rup_cert (-542662793522 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P02.g.lo = N3.frac (-542662793525) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-542662793525 : Int) * 1099511627776 = (-542662793525 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.lo))) = q11EdgeS001G029082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P02.g.hi = N3.frac (-271331396761) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-542662793522 : Int) * 549755813888 = (-271331396761 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P02AtanValue.hi))) = q11EdgeS001G029082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P02.l.lo = N3.frac (353743703273) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (353743703273 : Int) * 549755813888 = (353743703273 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.lo) = q11EdgeS001G029082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P02.l.hi = N3.frac (707487406547) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (707487406547 : Int) * 1099511627776 = (707487406547 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P02LogValue.hi) = q11EdgeS001G029082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P02.a.lo = N3.frac (1656666326615) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656666326615 : Int) * 1099511627776 = (1656666326615 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G029082P02AtanValue.lo = q11EdgeS001G029082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P02.a.hi = N3.frac (1656666326617) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656666326617 : Int) * 1099511627776 = (1656666326617 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G029082P02AtanValue.hi = q11EdgeS001G029082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P02_exact : edge (q11EdgeS001G029082X - pinnedEdge 2) q11EdgeS001G029082Y = q11EdgeS001G029082P02 := by
  rw [q11EdgeS001G029082P02U_exact]
  exact q11EdgeS001G029082P02AtU_exact

end Li2Lean.P0.Q11Data
end
