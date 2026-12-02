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
def q11EdgeS001G029082P00U : Rat := ((26940758366308261239 : Rat) / 12535586291083805000)
def q11EdgeS001G029082P00LogArgument : Rat := ((728137187215215845569350575939469815121 : Rat) / 157140923661208226299241533278025000000)
def q11EdgeS001G029082P00AtanArgument : Rat := ((8980252788769420413 : Rat) / 509108792500000000)
theorem q11EdgeS001G029082P00U_exact : q11EdgeS001G029082X - pinnedEdge 0 = q11EdgeS001G029082P00U := by
  have hBridge1 : q11EdgeS001G029082X = N3.frac (30074654939079212489) (12535586291083805000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30074654939079212489 : Int) * 32 - (8 : Int) * 12535586291083805000) * (12535586291083805000 : Int) = (26940758366308261239 : Int) * 12535586291083805000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G029082X - pinnedEdge 0) = N3.frac (26940758366308261239) (12535586291083805000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G029082P00U = N3.frac (26940758366308261239) (12535586291083805000) := rfl
  have hInt9 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (26940758366308261239 : Int) * 12535586291083805000 = (26940758366308261239 : Int) * 12535586291083805000 := rfl
  have hBridge12 : (q11EdgeS001G029082X - pinnedEdge 0) = q11EdgeS001G029082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G029082P00LogArgument_exact : q11EdgeS001G029082P00U ^ 2 + q11EdgeS001G029082Y ^ 2 = q11EdgeS001G029082P00LogArgument := by
  have hBridge1 : q11EdgeS001G029082P00U = N3.frac (26940758366308261239) (12535586291083805000) := rfl
  have hInt2 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (26940758366308261239 : Int) * (26940758366308261239 : Int) * (157140923661208226299241533278025000000 : Int) = (725804461351808573063100575939469815121 : Int) * 12535586291083805000 * 12535586291083805000 := rfl
  have hBridge6 : (q11EdgeS001G029082P00U * q11EdgeS001G029082P00U) = N3.frac (725804461351808573063100575939469815121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00U ^ 2) = (q11EdgeS001G029082P00U * q11EdgeS001G029082P00U) := pow_two q11EdgeS001G029082P00U
  have hBridge8 : (q11EdgeS001G029082P00U ^ 2) = N3.frac (725804461351808573063100575939469815121) (157140923661208226299241533278025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((725804461351808573063100575939469815121 : Int) * 6285636946448329051969661331121 + (93309034536290900250000000000 : Int) * 157140923661208226299241533278025000000) * (157140923661208226299241533278025000000 : Int) = (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 * 6285636946448329051969661331121 := rfl
  have hBridge21 : ((q11EdgeS001G029082P00U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G029082P00LogArgument = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := rfl
  have hInt23 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 = (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 := rfl
  have hBridge26 : ((q11EdgeS001G029082P00U ^ 2) + (q11EdgeS001G029082Y ^ 2)) = q11EdgeS001G029082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G029082P00AtanArgument_exact : q11EdgeS001G029082P00U / q11EdgeS001G029082Y = q11EdgeS001G029082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G029082P00U = N3.frac (26940758366308261239) (12535586291083805000) := rfl
  have hBridge2 : q11EdgeS001G029082Y = N3.frac (305465275500000) (2507117258216761) := rfl
  have hInt3 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (305465275500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (26940758366308261239 : Int) * 2507117258216761 * (509108792500000000 : Int) = (8980252788769420413 : Int) * 12535586291083805000 * (305465275500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G029082P00U / q11EdgeS001G029082Y) = N3.frac (8980252788769420413) (509108792500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G029082P00AtanArgument = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hInt10 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8980252788769420413 : Int) * 509108792500000000 = (8980252788769420413 : Int) * 509108792500000000 := rfl
  have hBridge13 : (q11EdgeS001G029082P00U / q11EdgeS001G029082Y) = q11EdgeS001G029082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G029082P00LogK : Int := 2
def q11EdgeS001G029082P00LogDown : Rat := ((39802813083 : Rat) / 34359738368)
def q11EdgeS001G029082P00LogUp : Rat := ((1273690018657 : Rat) / 1099511627776)
def q11EdgeS001G029082P00LogY : Rat := ((5443074715 : Rat) / 74162551451)
theorem q11EdgeS001G029082P00LogK_exact : logRed q11EdgeS001G029082P00LogArgument = q11EdgeS001G029082P00LogK := by
  have hBridge1 : q11EdgeS001G029082P00LogArgument = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := rfl
  have hInt2 : (157140923661208226299241533278025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-24512986371888437776364284270340768719 : Int) * 728137187215215845569350575939469815121 + (113584778116446321094817457388456383358 : Int) * 157140923661208226299241533278025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G029082P00LogArgument.num = (728137187215215845569350575939469815121 : Int) ∧ q11EdgeS001G029082P00LogArgument.den = (157140923661208226299241533278025000000 : Nat) := N3.canonical hInt2 (-24512986371888437776364284270340768719) (113584778116446321094817457388456383358) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 728137187215215845569350575939469815121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (728137187215215845569350575939469815121 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 728137187215215845569350575939469815121 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 157140923661208226299241533278025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (157140923661208226299241533278025000000 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 157140923661208226299241533278025000000 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1257127389289665810393932266224200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (728137187215215845569350575939469815121 : Int) * 1 * (1257127389289665810393932266224200000000 : Int) = (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G029082P00LogArgument / pow2z (3 : Int)) = N3.frac (728137187215215845569350575939469815121) (1257127389289665810393932266224200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1257127389289665810393932266224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257127389289665810393932266224199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (728137187215215845569350575939469815121 : Int) * 3 ≤ (4 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2844097995513015704867677337078390554637 rfl
  have hBridge42 : (q11EdgeS001G029082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1257127389289665810393932266224200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257127389289665810393932266224199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (728137187215215845569350575939469815121 : Int) * 3 < (2 : Int) * 1257127389289665810393932266224200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 329843216933684084079812804629990554636 rfl
  have hBridge46 : (q11EdgeS001G029082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 126 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G029082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G029082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 728137187215215845569350575939469815121 : Int) - (Nat.log2 157140923661208226299241533278025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G029082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G029082P00LogDown_exact : rdn (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK) = q11EdgeS001G029082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogArgument = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (728137187215215845569350575939469815121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK) = N3.frac (728137187215215845569350575939469815121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273690018656 : Int) * 628563694644832905196966133112100000000 ≤ (728137187215215845569350575939469815121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 578520482818415808258728530770888400896 rfl
  have hInt18 : (728137187215215845569350575939469815121 : Int) * 1099511627776 < ((1273690018656 : Int)+1) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50043211826417096938237602341211599103 rfl
  have hBridge19 : (rdn (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK)) = N3.frac (1273690018656) 1099511627776 := root129_rdn_cert (1273690018656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P00LogDown = N3.frac (39802813083) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273690018656 : Int) * 34359738368 = (39802813083 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK)) = q11EdgeS001G029082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P00LogUp_exact : rup (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK) = q11EdgeS001G029082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G029082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G029082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G029082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogArgument = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := rfl
  have hInt10 : (157140923661208226299241533278025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (628563694644832905196966133112100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (728137187215215845569350575939469815121 : Int) * 1 * (628563694644832905196966133112100000000 : Int) = (728137187215215845569350575939469815121 : Int) * 157140923661208226299241533278025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK) = N3.frac (728137187215215845569350575939469815121) (628563694644832905196966133112100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (628563694644832905196966133112100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273690018657 : Int)-1) * 628563694644832905196966133112100000000 < (728137187215215845569350575939469815121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 578520482818415808258728530770888400895 rfl
  have hInt18 : (728137187215215845569350575939469815121 : Int) * 1099511627776 ≤ (1273690018657 : Int) * 628563694644832905196966133112100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50043211826417096938237602341211599104 rfl
  have hBridge19 : (rup (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK)) = N3.frac (1273690018657) 1099511627776 := root129_rup_cert (1273690018657 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G029082P00LogUp = N3.frac (1273690018657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273690018657 : Int) * 1099511627776 = (1273690018657 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G029082P00LogArgument / pow2z q11EdgeS001G029082P00LogK)) = q11EdgeS001G029082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G029082P00LogY_exact : logCoordinate q11EdgeS001G029082P00LogDown = q11EdgeS001G029082P00LogY := by
  have hBridge1 : q11EdgeS001G029082P00LogDown = N3.frac (39802813083) (34359738368) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((39802813083 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (5443074715 : Int) * 34359738368 * 1 := rfl
  have hBridge7 : (q11EdgeS001G029082P00LogDown - (1 : Rat)) = N3.frac (5443074715) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((39802813083 : Int) * 1 + (1 : Int) * 34359738368) * (34359738368 : Int) = (74162551451 : Int) * 34359738368 * 1 := rfl
  have hBridge13 : (q11EdgeS001G029082P00LogDown + (1 : Rat)) = N3.frac (74162551451) (34359738368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5443074715 : Int) * 34359738368 * (74162551451 : Int) = (5443074715 : Int) * 34359738368 * (74162551451 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G029082P00LogDown - (1 : Rat)) / (q11EdgeS001G029082P00LogDown + (1 : Rat))) = N3.frac (5443074715) (74162551451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G029082P00LogDown = ((q11EdgeS001G029082P00LogDown - (1 : Rat)) / (q11EdgeS001G029082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G029082P00LogDown = N3.frac (5443074715) (74162551451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt23 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5443074715 : Int) * 74162551451 = (5443074715 : Int) * 74162551451 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G029082P00LogDown = q11EdgeS001G029082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G029082P00LogH0 : Rat := ((3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668 : Rat) / 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693)
def q11EdgeS001G029082P00LogH1 : Rat := ((212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991 : Rat) / 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493)
def q11EdgeS001G029082P00LogH2 : Rat := ((115748668856941745964238259382059081777615444546673833153428643011168 : Rat) / 576515800960479238742371567276974851748999399844241603321760903336465)
def q11EdgeS001G029082P00LogH3 : Rat := ((3007444069456983433619277691748809646961407999 : Rat) / 20963890624450700629885335948782260973864565093)
def q11EdgeS001G029082P00LogH4 : Rat := ((60767567976122095240436 : Rat) / 544508319734499998334699)
def q11EdgeS001G029082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P00LogP1 : Rat := ((29627062353072331225 : Rat) / 5500084037722222205401)
def q11EdgeS001G029082P00LogP2 : Rat := ((877762823672835820035292976656110000625 : Rat) / 30250924422006783015707555481648284233570801)
def q11EdgeS001G029082P00LogP3 : Rat := ((26005533908163940972813226894100576711179176810704957015625 : Rat) / 166382626539820848121896556212691154905916132711180837899498096201)
def q11EdgeS001G029082P00LogP4 : Rat := ((770467574622109867072105486366045586472818383512693500441316552920137500390625 : Rat) / 915118428385966419075045045468730197615840332306975727980328111345717042866287079781601)
def q11EdgeS001G029082P00LogP5 : Rat := ((22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625 : Rat) / 5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001)
def q11EdgeS001G029082P00LogP6 : Rat := ((676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625 : Rat) / 27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401)
theorem q11EdgeS001G029082P00LogH6_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 6 0 = q11EdgeS001G029082P00LogH6 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G029082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G029082P00LogH5_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 5 1 = q11EdgeS001G029082P00LogH5 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5500084037722222205401 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH6)) = q11EdgeS001G029082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 5 0 q11EdgeS001G029082P00LogH6 q11EdgeS001G029082P00LogH5 q11EdgeS001G029082P00LogH6_exact hBridge32
theorem q11EdgeS001G029082P00LogH4_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 4 2 = q11EdgeS001G029082P00LogH4 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH4 = N3.frac (60767567976122095240436) (544508319734499998334699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60500924414944444259411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (1 : Int) * (60500924414944444259411 : Int) = (29627062353072331225 : Int) * 5500084037722222205401 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH5) = N3.frac (29627062353072331225) (60500924414944444259411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60500924414944444259411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (544508319734499998334699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60500924414944444259411 + (29627062353072331225 : Int) * 9) * (544508319734499998334699 : Int) = (60767567976122095240436 : Int) * 9 * 60500924414944444259411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH5)) = N3.frac (60767567976122095240436) (544508319734499998334699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (544508319734499998334699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (544508319734499998334699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60767567976122095240436 : Int) * 544508319734499998334699 = (60767567976122095240436 : Int) * 544508319734499998334699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH5)) = q11EdgeS001G029082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 4 1 q11EdgeS001G029082P00LogH5 q11EdgeS001G029082P00LogH4 q11EdgeS001G029082P00LogH5_exact hBridge32
theorem q11EdgeS001G029082P00LogH3_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 3 3 = q11EdgeS001G029082P00LogH3 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH3 = N3.frac (3007444069456983433619277691748809646961407999) (20963890624450700629885335948782260973864565093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH4 = N3.frac (60767567976122095240436) (544508319734499998334699) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (544508319734499998334699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2994841517778671518555047992683180139123509299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (60767567976122095240436 : Int) * (2994841517778671518555047992683180139123509299 : Int) = (1800364525473130723461385580804215405414100 : Int) * 5500084037722222205401 * 544508319734499998334699 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH4) = N3.frac (1800364525473130723461385580804215405414100) (2994841517778671518555047992683180139123509299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2994841517778671518555047992683180139123509299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20963890624450700629885335948782260973864565093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2994841517778671518555047992683180139123509299 + (1800364525473130723461385580804215405414100 : Int) * 7) * (20963890624450700629885335948782260973864565093 : Int) = (3007444069456983433619277691748809646961407999 : Int) * 7 * 2994841517778671518555047992683180139123509299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH4)) = N3.frac (3007444069456983433619277691748809646961407999) (20963890624450700629885335948782260973864565093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20963890624450700629885335948782260973864565093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20963890624450700629885335948782260973864565093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3007444069456983433619277691748809646961407999 : Int) * 20963890624450700629885335948782260973864565093 = (3007444069456983433619277691748809646961407999 : Int) * 20963890624450700629885335948782260973864565093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH4)) = q11EdgeS001G029082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 3 2 q11EdgeS001G029082P00LogH4 q11EdgeS001G029082P00LogH3 q11EdgeS001G029082P00LogH4_exact hBridge32
theorem q11EdgeS001G029082P00LogH2_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 2 4 = q11EdgeS001G029082P00LogH2 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH2 = N3.frac (115748668856941745964238259382059081777615444546673833153428643011168) (576515800960479238742371567276974851748999399844241603321760903336465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH3 = N3.frac (3007444069456983433619277691748809646961407999) (20963890624450700629885335948782260973864565093) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20963890624450700629885335948782260973864565093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (115303160192095847748474313455394970349799879968848320664352180667293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (3007444069456983433619277691748809646961407999 : Int) * (115303160192095847748474313455394970349799879968848320664352180667293 : Int) = (89101732969179643152789185332822285563112915565102497815292468775 : Int) * 5500084037722222205401 * 20963890624450700629885335948782260973864565093 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH3) = N3.frac (89101732969179643152789185332822285563112915565102497815292468775) (115303160192095847748474313455394970349799879968848320664352180667293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (115303160192095847748474313455394970349799879968848320664352180667293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (576515800960479238742371567276974851748999399844241603321760903336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 115303160192095847748474313455394970349799879968848320664352180667293 + (89101732969179643152789185332822285563112915565102497815292468775 : Int) * 5) * (576515800960479238742371567276974851748999399844241603321760903336465 : Int) = (115748668856941745964238259382059081777615444546673833153428643011168 : Int) * 5 * 115303160192095847748474313455394970349799879968848320664352180667293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH3)) = N3.frac (115748668856941745964238259382059081777615444546673833153428643011168) (576515800960479238742371567276974851748999399844241603321760903336465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (576515800960479238742371567276974851748999399844241603321760903336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (576515800960479238742371567276974851748999399844241603321760903336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (115748668856941745964238259382059081777615444546673833153428643011168 : Int) * 576515800960479238742371567276974851748999399844241603321760903336465 = (115748668856941745964238259382059081777615444546673833153428643011168 : Int) * 576515800960479238742371567276974851748999399844241603321760903336465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH3)) = q11EdgeS001G029082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 2 3 q11EdgeS001G029082P00LogH3 q11EdgeS001G029082P00LogH2 q11EdgeS001G029082P00LogH3_exact hBridge32
theorem q11EdgeS001G029082P00LogH1_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 1 5 = q11EdgeS001G029082P00LogH1 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH1 = N3.frac (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991) (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH2 = N3.frac (115748668856941745964238259382059081777615444546673833153428643011168) (576515800960479238742371567276974851748999399844241603321760903336465) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (576515800960479238742371567276974851748999399844241603321760903336465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (115748668856941745964238259382059081777615444546673833153428643011168 : Int) * (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) = (685858605901946917516342993019936764969662186329493915254625902051097023611477894024160 : Int) * 5500084037722222205401 * 576515800960479238742371567276974851748999399844241603321760903336465 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH2) = N3.frac (685858605901946917516342993019936764969662186329493915254625902051097023611477894024160) (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 + (685858605901946917516342993019936764969662186329493915254625902051097023611477894024160 : Int) * 3) * (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) = (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991 : Int) * 3 * 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH2)) = N3.frac (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991) (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991 : Int) * 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 = (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991 : Int) * 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH2)) = q11EdgeS001G029082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 1 4 q11EdgeS001G029082P00LogH2 q11EdgeS001G029082P00LogH1 q11EdgeS001G029082P00LogH2_exact hBridge32
theorem q11EdgeS001G029082P00LogH0_exact : hsum (q11EdgeS001G029082P00LogY ^ 2) 0 6 = q11EdgeS001G029082P00LogH0 := by
  have hBridge1 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt2 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge6 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge8 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G029082P00LogH0 = N3.frac (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668) (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G029082P00LogH1 = N3.frac (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991) (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493) := rfl
  have hInt19 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (29627062353072331225 : Int) * (212078215563060189723851748496296612414228778949240887078710419622911733925723793323573991 : Int) * (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) = (6283254516215099121568055812299312334266158940275484958509638427181290484504353539234933397148801751147168975 : Int) * 5500084037722222205401 * 634177070871474728419006216509830026947777350288734179490367381162581910706336946288649493 := rfl
  have hBridge23 : ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH1) = N3.frac (6283254516215099121568055812299312334266158940275484958509638427181290484504353539234933397148801751147168975) (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 + (6283254516215099121568055812299312334266158940275484958509638427181290484504353539234933397148801751147168975 : Int) * 1) * (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) = (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668 : Int) * 1 * 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH1)) = N3.frac (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668) (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668 : Int) * 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 = (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668 : Int) * 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G029082P00LogY ^ 2) * q11EdgeS001G029082P00LogH1)) = q11EdgeS001G029082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 0 5 q11EdgeS001G029082P00LogH1 q11EdgeS001G029082P00LogH0 q11EdgeS001G029082P00LogH1_exact hBridge32
theorem q11EdgeS001G029082P00LogP0_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P00LogP0 := by
  have hBridge1 : q11EdgeS001G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G029082P00LogP1_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P00LogP1 := by
  have hBridge1 : q11EdgeS001G029082P00LogP1 = N3.frac (29627062353072331225) (5500084037722222205401) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (29627062353072331225 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 1 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP0 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29627062353072331225 : Int) * 5500084037722222205401 = (29627062353072331225 : Int) * 5500084037722222205401 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP0 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 0 q11EdgeS001G029082P00LogP0 q11EdgeS001G029082P00LogP1 q11EdgeS001G029082P00LogP0_exact hBridge19
theorem q11EdgeS001G029082P00LogP2_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P00LogP2 := by
  have hBridge1 : q11EdgeS001G029082P00LogP2 = N3.frac (877762823672835820035292976656110000625) (30250924422006783015707555481648284233570801) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP1 = N3.frac (29627062353072331225) (5500084037722222205401) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (30250924422006783015707555481648284233570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29627062353072331225 : Int) * (29627062353072331225 : Int) * (30250924422006783015707555481648284233570801 : Int) = (877762823672835820035292976656110000625 : Int) * 5500084037722222205401 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP1 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (877762823672835820035292976656110000625) (30250924422006783015707555481648284233570801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (30250924422006783015707555481648284233570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (30250924422006783015707555481648284233570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (877762823672835820035292976656110000625 : Int) * 30250924422006783015707555481648284233570801 = (877762823672835820035292976656110000625 : Int) * 30250924422006783015707555481648284233570801 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP1 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 1 q11EdgeS001G029082P00LogP1 q11EdgeS001G029082P00LogP2 q11EdgeS001G029082P00LogP1_exact hBridge19
theorem q11EdgeS001G029082P00LogP3_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P00LogP3 := by
  have hBridge1 : q11EdgeS001G029082P00LogP3 = N3.frac (26005533908163940972813226894100576711179176810704957015625) (166382626539820848121896556212691154905916132711180837899498096201) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP2 = N3.frac (877762823672835820035292976656110000625) (30250924422006783015707555481648284233570801) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (30250924422006783015707555481648284233570801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (166382626539820848121896556212691154905916132711180837899498096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (877762823672835820035292976656110000625 : Int) * (29627062353072331225 : Int) * (166382626539820848121896556212691154905916132711180837899498096201 : Int) = (26005533908163940972813226894100576711179176810704957015625 : Int) * 30250924422006783015707555481648284233570801 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP2 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (26005533908163940972813226894100576711179176810704957015625) (166382626539820848121896556212691154905916132711180837899498096201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (166382626539820848121896556212691154905916132711180837899498096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (166382626539820848121896556212691154905916132711180837899498096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26005533908163940972813226894100576711179176810704957015625 : Int) * 166382626539820848121896556212691154905916132711180837899498096201 = (26005533908163940972813226894100576711179176810704957015625 : Int) * 166382626539820848121896556212691154905916132711180837899498096201 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP2 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 2 q11EdgeS001G029082P00LogP2 q11EdgeS001G029082P00LogP3 q11EdgeS001G029082P00LogP2_exact hBridge19
theorem q11EdgeS001G029082P00LogP4_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P00LogP4 := by
  have hBridge1 : q11EdgeS001G029082P00LogP4 = N3.frac (770467574622109867072105486366045586472818383512693500441316552920137500390625) (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP3 = N3.frac (26005533908163940972813226894100576711179176810704957015625) (166382626539820848121896556212691154905916132711180837899498096201) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (166382626539820848121896556212691154905916132711180837899498096201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26005533908163940972813226894100576711179176810704957015625 : Int) * (29627062353072331225 : Int) * (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 : Int) = (770467574622109867072105486366045586472818383512693500441316552920137500390625 : Int) * 166382626539820848121896556212691154905916132711180837899498096201 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP3 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (770467574622109867072105486366045586472818383512693500441316552920137500390625) (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (770467574622109867072105486366045586472818383512693500441316552920137500390625 : Int) * 915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 = (770467574622109867072105486366045586472818383512693500441316552920137500390625 : Int) * 915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP3 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 3 q11EdgeS001G029082P00LogP3 q11EdgeS001G029082P00LogP4 q11EdgeS001G029082P00LogP3_exact hBridge19
theorem q11EdgeS001G029082P00LogP5_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P00LogP5 := by
  have hBridge1 : q11EdgeS001G029082P00LogP5 = N3.frac (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625) (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP4 = N3.frac (770467574622109867072105486366045586472818383512693500441316552920137500390625) (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (770467574622109867072105486366045586472818383512693500441316552920137500390625 : Int) * (29627062353072331225 : Int) * (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 : Int) = (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625 : Int) * 915118428385966419075045045468730197615840332306975727980328111345717042866287079781601 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP4 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625) (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625 : Int) * 5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 = (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625 : Int) * 5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP4 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 4 q11EdgeS001G029082P00LogP4 q11EdgeS001G029082P00LogP5 q11EdgeS001G029082P00LogP4_exact hBridge19
theorem q11EdgeS001G029082P00LogP6_exact : (q11EdgeS001G029082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P00LogP6 := by
  have hBridge1 : q11EdgeS001G029082P00LogP6 = N3.frac (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625) (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401) := rfl
  have hBridge2 : q11EdgeS001G029082P00LogP5 = N3.frac (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625) (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001) := rfl
  have hBridge3 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hInt4 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge8 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge10 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge9.trans hBridge8
  have hInt11 : (5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22826690874349658307657006910330136525628720463650659887434711454712396420292099604212316884765625 : Int) * (29627062353072331225 : Int) * (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 : Int) = (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625 : Int) * 5033228260591100425924717307661607769828583515167531342181685615633466927907411145620731015515496911642627001 * 5500084037722222205401 := rfl
  have hBridge15 : (q11EdgeS001G029082P00LogP5 * (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625) (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625 : Int) * 27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 = (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625 : Int) * 27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 := rfl
  have hBridge19 : (q11EdgeS001G029082P00LogP5 * (q11EdgeS001G029082P00LogY ^ 2)) = q11EdgeS001G029082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00LogY ^ 2) 5 q11EdgeS001G029082P00LogP5 q11EdgeS001G029082P00LogP6 q11EdgeS001G029082P00LogP5_exact hBridge19
def q11EdgeS001G029082P00LogPositive : QI := ⟨((842966135893 : Rat) / 549755813888), ((421483067947 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P00LogPositive_exact : logPos q11EdgeS001G029082P00LogArgument q11EdgeS001G029082P00LogK = q11EdgeS001G029082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G029082P00LogArgument q11EdgeS001G029082P00LogK q11EdgeS001G029082P00LogDown q11EdgeS001G029082P00LogUp q11EdgeS001G029082P00LogY q11EdgeS001G029082P00LogH0 q11EdgeS001G029082P00LogP6 q11EdgeS001G029082P00LogPositive
    q11EdgeS001G029082P00LogDown_exact q11EdgeS001G029082P00LogUp_exact q11EdgeS001G029082P00LogY_exact q11EdgeS001G029082P00LogH0_exact q11EdgeS001G029082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00LogDown = N3.frac (39802813083) (34359738368) := rfl
  have hBridge5 : q11EdgeS001G029082P00LogUp = N3.frac (1273690018657) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P00LogY = N3.frac (5443074715) (74162551451) := rfl
  have hBridge7 : q11EdgeS001G029082P00LogH0 = N3.frac (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668) (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693) := rfl
  have hBridge8 : q11EdgeS001G029082P00LogP6 = N3.frac (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625) (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt11 : (0 : Int) * 34359738368 < (39802813083 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39802813082 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G029082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (74162551451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74162551450 rfl
  have hInt15 : (0 : Int) * 74162551451 ≤ (5443074715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5443074715 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G029082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5443074715 : Int) * (3494310439105847694287397150021793496825474534951374705090417770061173871524340277454401527149388161519487680668 : Int) * (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) = (19019792797457586793416781370446685881522173209070211411768234753006659503312795071268137517884220729687059374397985109620 : Int) * 74162551451 * 3488027184589632595165829094209494184491208376011099220131908131633992581039835923915166593752239359768340511693 := rfl
  have hBridge21 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0) = N3.frac (19019792797457586793416781370446685881522173209070211411768234753006659503312795071268137517884220729687059374397985109620) (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (19019792797457586793416781370446685881522173209070211411768234753006659503312795071268137517884220729687059374397985109620 : Int) * (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) = (38039585594915173586833562740893371763044346418140422823536469506013319006625590142536275035768441459374118748795970219240 : Int) * 1 * 258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) = N3.frac (38039585594915173586833562740893371763044346418140422823536469506013319006625590142536275035768441459374118748795970219240) (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2053055143476957403861473767042962086586987072186548017132059766853277929477157378300004377915214762112023744696625742584077581915197650163851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5443074715 : Int) * (676287793848664497518836632933427092849462527633501139740942577687044019213088909103050276217740579706378906494140625 : Int) * (2053055143476957403861473767042962086586987072186548017132059766853277929477157378300004377915214762112023744696625742584077581915197650163851 : Int) = (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 74162551451 * 27683178414289496851543182313092046461326203815837323289882881228237395657305422744361351866230236206979816745364225543223450632401 := rfl
  have hBridge31 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) = N3.frac (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875) (2053055143476957403861473767042962086586987072186548017132059766853277929477157378300004377915214762112023744696625742584077581915197650163851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (74162551451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (5443074715 : Int) * (5443074715 : Int) * (5500084037722222205401 : Int) = (29627062353072331225 : Int) * 74162551451 * 74162551451 := rfl
  have hBridge36 : (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) = N3.frac (29627062353072331225) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G029082P00LogY ^ 2) = (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogY) := pow_two q11EdgeS001G029082P00LogY
  have hBridge38 : (q11EdgeS001G029082P00LogY ^ 2) = N3.frac (29627062353072331225) (5500084037722222205401) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5500084037722222205401 - (29627062353072331225 : Int) * 1) * (5500084037722222205401 : Int) = (5470456975369149874176 : Int) * 1 * 5500084037722222205401 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2)) = N3.frac (5470456975369149874176) (5500084037722222205401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2053055143476957403861473767042962086586987072186548017132059766853277929477157378300004377915214762112023744696625742584077581915197650163851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5500084037722222205401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2041996041046355660517735767584878547434463683839309861841849073206486599852746300066981831950779822278021920130080199159498455834198986981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5470456975369149874176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 5500084037722222205401 * (2041996041046355660517735767584878547434463683839309861841849073206486599852746300066981831950779822278021920130080199159498455834198986981376 : Int) = (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 2053055143476957403861473767042962086586987072186548017132059766853277929477157378300004377915214762112023744696625742584077581915197650163851 * (5470456975369149874176 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))) = N3.frac (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875) (2041996041046355660517735767584878547434463683839309861841849073206486599852746300066981831950779822278021920130080199159498455834198986981376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2041996041046355660517735767584878547434463683839309861841849073206486599852746300066981831950779822278021920130080199159498455834198986981376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * (1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 : Int) = (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 1 * 2041996041046355660517735767584878547434463683839309861841849073206486599852746300066981831950779822278021920130080199159498455834198986981376 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2)))) = N3.frac (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875) (1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G029082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G029082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G029082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G029082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273690018657 : Int) * 34359738368 - (39802813083 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge70 : (q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273690018656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (39802813083 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 34359738368 * (1273690018656 : Int) = (1 : Int) * 1099511627776 * (39802813083 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) / q11EdgeS001G029082P00LogDown) = N3.frac (1) (1273690018656) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((38039585594915173586833562740893371763044346418140422823536469506013319006625590142536275035768441459374118748795970219240 : Int) * 1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 - (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543) * (7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816 : Int) = (1050979375544699202695466441558588913767824510759678984374061926835657344393944501352231685999603694226904094456088780668770442297120721736755 : Int) * 258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 * 1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) = N3.frac (1050979375544699202695466441558588913767824510759678984374061926835657344393944501352231685999603694226904094456088780668770442297120721736755) (7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G029082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((1050979375544699202695466441558588913767824510759678984374061926835657344393944501352231685999603694226904094456088780668770442297120721736755 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816) * (3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000 : Int) = (5225565893891173203217383490536965130768121428963650400345371783287001352727950505152864273496856074588902909264512930049470444907980047577875725148774039247 : Int) * 7146986143662244811812075186547074916020622893437584516446471756222703099484612050234436411827729377973076720455280697058244595419696454434816 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogK : Rat) * L2.lo)) = N3.frac (5225565893891173203217383490536965130768121428963650400345371783287001352727950505152864273496856074588902909264512930049470444907980047577875725148774039247) (3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((38039585594915173586833562740893371763044346418140422823536469506013319006625590142536275035768441459374118748795970219240 : Int) * 1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 + (3681084990760798262962959912935673287384866785501898840647606194875272484070738438185746287854549583829233150147606131591796875 : Int) * 258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543) * (2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272 : Int) = (350326458514916912628445697578090131735535203395234124169686317806475470293557585055669558779246098224978019383420796644290836260987668964335 : Int) * 258680995539615301660172454076384338630014527443085300060098611819111255491919118787956663868386866665286852639319779616543 * 1020998020523177830258867883792439273717231841919654930920924536603243299926373150033490915975389911139010960065040099579749227917099493490688 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) = N3.frac (350326458514916912628445697578090131735535203395234124169686317806475470293557585055669558779246098224978019383420796644290836260987668964335) (2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273690018656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((350326458514916912628445697578090131735535203395234124169686317806475470293557585055669558779246098224978019383420796644290836260987668964335 : Int) * 1273690018656 + (1 : Int) * 2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272) * (90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504 : Int) = (13303536399371670663421308908990995617369009297859069914088135701453963670033965441324064117270399908938558365576989695515497153571516108579 : Int) * 2382328714554081603937358395515691638673540964479194838815490585407567699828204016744812137275909792657692240151760232352748198473232151478272 * 1273690018656 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) / q11EdgeS001G029082P00LogDown)) = N3.frac (13303536399371670663421308908990995617369009297859069914088135701453963670033965441324064117270399908938558365576989695515497153571516108579) (90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G029082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13303536399371670663421308908990995617369009297859069914088135701453963670033965441324064117270399908938558365576989695515497153571516108579 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504) * (43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000 : Int) = (66146403720175613000138519121034849912598638686278252982224326589016868587975312304238152819984809255092824882905940069802242162895201338835243767955883647 : Int) * 90468179033699301415342723880342720455957251815665626790461667800287381006134329749802992554781384531304768613357983507066387283793626005504 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) / q11EdgeS001G029082P00LogDown)) + ((q11EdgeS001G029082P00LogK : Rat) * L2.hi)) = N3.frac (66146403720175613000138519121034849912598638686278252982224326589016868587975312304238152819984809255092824882905940069802242162895201338835243767955883647) (43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685932271786 : Int) * 3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000 ≤ (5225565893891173203217383490536965130768121428963650400345371783287001352727950505152864273496856074588902909264512930049470444907980047577875725148774039247 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3298570296351204908538216519860437564340877398766528397346855343484430741270900722989760931489206886389764670366608144460221453999463594564923663279479324672 rfl
  have hInt114 : (5225565893891173203217383490536965130768121428963650400345371783287001352727950505152864273496856074588902909264512930049470444907980047577875725148774039247 : Int) * 1099511627776 < ((1685932271786 : Int)+1) * 3407948562461016088396108239434754808435737082213203676436649206267692136518770241849153715051521958338297233798637722519991204938743808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109378266109811179857891719574317244094859683446675279089793862783261395247869518859392783562315071948532563432029578059769750939280213435076336720520675327 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogK : Rat) * L2.lo))) = N3.frac (1685932271786) 1099511627776 := root129_rdn_cert (1685932271786 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685932271788 : Int)-1) * 43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000 < (66146403720175613000138519121034849912598638686278252982224326589016868587975312304238152819984809255092824882905940069802242162895201338835243767955883647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36196825221598765414405614982342440547624029195749172861696932248966906820483857244900922935923387723859988134797954766836173019976375182933256869429379071 rfl
  have hInt118 : (66146403720175613000138519121034849912598638686278252982224326589016868587975312304238152819984809255092824882905940069802242162895201338835243767955883647 : Int) * 1099511627776 ≤ (1685932271788 : Int) * 43138589398240709979697572651072845676401735217888654132109483623641672614161648631001945760145847573902496630362502816708749429604352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6941764176641944565291957668730405128777706022139481270412551374674765793677791386101022824222459850042508495564548049872576409627976817066743130570620928 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) / q11EdgeS001G029082P00LogDown)) + ((q11EdgeS001G029082P00LogK : Rat) * L2.hi))) = N3.frac (1685932271788) 1099511627776 := root129_rup_cert (1685932271788 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G029082P00LogPositive.lo = N3.frac (842966135893) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G029082P00LogPositive.hi = N3.frac (421483067947) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685932271786 : Int) * 549755813888 = (842966135893 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogK : Rat) * L2.lo))) = q11EdgeS001G029082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685932271788 : Int) * 274877906944 = (421483067947 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G029082P00LogY * q11EdgeS001G029082P00LogP6) / ((1 : Rat) - (q11EdgeS001G029082P00LogY ^ 2))))) + ((q11EdgeS001G029082P00LogUp - q11EdgeS001G029082P00LogDown) / q11EdgeS001G029082P00LogDown)) + ((q11EdgeS001G029082P00LogK : Rat) * L2.hi))) = q11EdgeS001G029082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G029082P00LogValue : QI := ⟨((842966135893 : Rat) / 549755813888), ((421483067947 : Rat) / 274877906944)⟩
theorem q11EdgeS001G029082P00LogValue_exact : logI q11EdgeS001G029082P00LogArgument = q11EdgeS001G029082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G029082P00LogArgument q11EdgeS001G029082P00LogK q11EdgeS001G029082P00LogPositive q11EdgeS001G029082P00LogValue q11EdgeS001G029082P00LogK_exact q11EdgeS001G029082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00LogArgument = N3.frac (728137187215215845569350575939469815121) (157140923661208226299241533278025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (157140923661208226299241533278025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157140923661208226299241533278024999999 rfl
  have hInt7 : (0 : Int) * 157140923661208226299241533278025000000 < (728137187215215845569350575939469815121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 728137187215215845569350575939469815120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G029082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P00LogPositive.lo = N3.frac (842966135893) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G029082P00LogPositive.hi = N3.frac (421483067947) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G029082P00LogValue.lo = N3.frac (842966135893) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G029082P00LogValue.hi = N3.frac (421483067947) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842966135893 : Int) * 549755813888 = (842966135893 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G029082P00LogPositive.lo = q11EdgeS001G029082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421483067947 : Int) * 274877906944 = (421483067947 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G029082P00LogPositive.hi = q11EdgeS001G029082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G029082P00AtanMagnitude : Rat := ((8980252788769420413 : Rat) / 509108792500000000)
def q11EdgeS001G029082P00AtanReduced : Rat := ((509108792500000000 : Rat) / 8980252788769420413)
def q11EdgeS001G029082P00AtanRatio : Rat := ((509108792500000000 : Rat) / 8980252788769420413)
def q11EdgeS001G029082P00AtanDown : Rat := ((7791693763 : Rat) / 137438953472)
def q11EdgeS001G029082P00AtanUp : Rat := ((62333550105 : Rat) / 1099511627776)
def q11EdgeS001G029082P00AtanIndex : Nat := 0
theorem q11EdgeS001G029082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G029082P00AtanArgument = q11EdgeS001G029082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G029082P00AtanArgument = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (0 : Int) * 509108792500000000 ≤ (8980252788769420413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8980252788769420413 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G029082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G029082P00AtanMagnitude = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8980252788769420413 : Int) * 509108792500000000 = (8980252788769420413 : Int) * 509108792500000000 := rfl
  have hBridge11 : q11EdgeS001G029082P00AtanArgument = q11EdgeS001G029082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G029082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G029082P00AtanMagnitude = q11EdgeS001G029082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G029082P00AtanMagnitude = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt5 : (1 : Int) * 509108792500000000 < (8980252788769420413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8471143996269420412 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (509108792500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 509108792500000000 * (8980252788769420413 : Int) = (509108792500000000 : Int) * 1 * (8980252788769420413 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G029082P00AtanMagnitude) = N3.frac (509108792500000000) (8980252788769420413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G029082P00AtanReduced = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hInt14 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (509108792500000000 : Int) * 8980252788769420413 = (509108792500000000 : Int) * 8980252788769420413 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G029082P00AtanMagnitude) = q11EdgeS001G029082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G029082P00AtanIndex_exact : atIdx q11EdgeS001G029082P00AtanReduced = q11EdgeS001G029082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G029082P00AtanReduced = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8980252788769420413 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8980252788769420412 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (509108792500000000 : Int) * 8 < (1 : Int) * 8980252788769420413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4907382448769420412 rfl
  have hBridge13 : q11EdgeS001G029082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G029082P00AtanIndex]
theorem q11EdgeS001G029082P00AtanRatio_exact : (q11EdgeS001G029082P00AtanReduced - (q11EdgeS001G029082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G029082P00AtanReduced * ((q11EdgeS001G029082P00AtanIndex : Rat) / 4)) = q11EdgeS001G029082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G029082P00AtanReduced = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G029082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G029082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G029082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((509108792500000000 : Int) * 1 - (0 : Int) * 8980252788769420413) * (8980252788769420413 : Int) = (509108792500000000 : Int) * 8980252788769420413 * 1 := rfl
  have hBridge16 : (q11EdgeS001G029082P00AtanReduced - ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (509108792500000000) (8980252788769420413) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509108792500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8980252788769420413 * 1 := rfl
  have hBridge22 : (q11EdgeS001G029082P00AtanReduced * ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G029082P00AtanReduced * ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (509108792500000000 : Int) * 1 * (8980252788769420413 : Int) = (509108792500000000 : Int) * 8980252788769420413 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P00AtanReduced - ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P00AtanReduced * ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (509108792500000000) (8980252788769420413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G029082P00AtanRatio = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hInt35 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8980252788769420413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (509108792500000000 : Int) * 8980252788769420413 = (509108792500000000 : Int) * 8980252788769420413 := rfl
  have hBridge38 : ((q11EdgeS001G029082P00AtanReduced - ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G029082P00AtanReduced * ((q11EdgeS001G029082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G029082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G029082P00AtanDown_exact : rdn q11EdgeS001G029082P00AtanRatio = q11EdgeS001G029082P00AtanDown := by
  have hBridge1 : q11EdgeS001G029082P00AtanRatio = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hInt2 : 0 < (8980252788769420413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (62333550104 : Int) * 8980252788769420413 ≤ (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1404424663224127048 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 < ((62333550104 : Int)+1) * 8980252788769420413 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7575828125545293364 rfl
  have hBridge5 : (rdn q11EdgeS001G029082P00AtanRatio) = N3.frac (62333550104) 1099511627776 := root129_rdn_cert (62333550104 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62333550104 : Int) * 137438953472 = (7791693763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G029082P00AtanRatio) = q11EdgeS001G029082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G029082P00AtanUp_exact : rup q11EdgeS001G029082P00AtanRatio = q11EdgeS001G029082P00AtanUp := by
  have hBridge1 : q11EdgeS001G029082P00AtanRatio = N3.frac (509108792500000000) (8980252788769420413) := rfl
  have hInt2 : 0 < (8980252788769420413 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((62333550105 : Int)-1) * 8980252788769420413 < (509108792500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404424663224127047 rfl
  have hInt4 : (509108792500000000 : Int) * 1099511627776 ≤ (62333550105 : Int) * 8980252788769420413 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7575828125545293365 rfl
  have hBridge5 : (rup q11EdgeS001G029082P00AtanRatio) = N3.frac (62333550105) 1099511627776 := root129_rup_cert (62333550105 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G029082P00AtanUp = N3.frac (62333550105) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (62333550105 : Int) * 1099511627776 = (62333550105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G029082P00AtanRatio) = q11EdgeS001G029082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G029082P00AtanH0 : Rat := ((1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051 : Rat) / (495 * 2 ^ 370))
def q11EdgeS001G029082P00AtanH1 : Rat := ((20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141 : Rat) / (495 * 2 ^ 296))
def q11EdgeS001G029082P00AtanH2 : Rat := ((665730670228170159917688500747127293830214890319680380449128857223771 : Rat) / (495 * 2 ^ 222))
def q11EdgeS001G029082P00AtanH3 : Rat := ((35236309862719223648362111761692208890502074095 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G029082P00AtanH4 : Rat := ((207237730820997031501103 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G029082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G029082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G029082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G029082P00AtanP1 : Rat := ((60710491696373100169 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G029082P00AtanP2 : Rat := ((3685763802015387145839840596984107828561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G029082P00AtanP3 : Rat := ((223764532697047708479160806993880633143489013650606332126809 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G029082P00AtanP4 : Rat := ((13584854804246921974305395487885286531340605385894029124192340342947046567330721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G029082P00AtanP5 : Rat := ((824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G029082P00AtanP6 : Rat := ((50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G029082P00AtanH6_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 6 0 = q11EdgeS001G029082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G029082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G029082P00AtanH5_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 5 1 = q11EdgeS001G029082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-60710491696373100169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH6)) = q11EdgeS001G029082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 5 0 q11EdgeS001G029082P00AtanH6 q11EdgeS001G029082P00AtanH5 q11EdgeS001G029082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bd0f072e8e8a69a0 : q11EdgeS001G029082P00AtanH4 = N3.frac (207237730820997031501103) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanH4_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 4 2 = q11EdgeS001G029082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH4 = N3.frac (207237730820997031501103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd0f072e8e8a69a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-60710491696373100169 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-60710491696373100169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH5) = N3.frac (-60710491696373100169) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-60710491696373100169 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207237730820997031501103 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH5)) = N3.frac (207237730820997031501103) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207237730820997031501103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207237730820997031501103 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH5)) = q11EdgeS001G029082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 4 1 q11EdgeS001G029082P00AtanH5 q11EdgeS001G029082P00AtanH4 q11EdgeS001G029082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f2b0415d16220366 : q11EdgeS001G029082P00AtanH3 = N3.frac (35236309862719223648362111761692208890502074095) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanH3_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 3 3 = q11EdgeS001G029082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH3 = N3.frac (35236309862719223648362111761692208890502074095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f2b0415d16220366
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH4 = N3.frac (207237730820997031501103) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_bd0f072e8e8a69a0
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60710491696373100169 : Int) * (207237730820997031501103 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-12581504536183343975780854597542247852986407 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH4) = N3.frac (-12581504536183343975780854597542247852986407) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-12581504536183343975780854597542247852986407 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35236309862719223648362111761692208890502074095 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH4)) = N3.frac (35236309862719223648362111761692208890502074095) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35236309862719223648362111761692208890502074095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35236309862719223648362111761692208890502074095 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH4)) = q11EdgeS001G029082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 3 2 q11EdgeS001G029082P00AtanH4 q11EdgeS001G029082P00AtanH3 q11EdgeS001G029082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_95bd7aaf90872cfc : q11EdgeS001G029082P00AtanH2 = N3.frac (665730670228170159917688500747127293830214890319680380449128857223771) (((495 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanH2_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 2 4 = q11EdgeS001G029082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH2 = N3.frac (665730670228170159917688500747127293830214890319680380449128857223771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_95bd7aaf90872cfc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH3 = N3.frac (35236309862719223648362111761692208890502074095) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_f2b0415d16220366
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-60710491696373100169 : Int) * (35236309862719223648362111761692208890502074095 : Int) * (((99 * 2 ^ 222 : Nat) : Int) : Int) = (-305601956761635000064024531321713068460886827639757691637099288865 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH3) = N3.frac (-305601956761635000064024531321713068460886827639757691637099288865) (((99 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 222 : Nat) : Int) + (-305601956761635000064024531321713068460886827639757691637099288865 : Int) * 5) * (((495 * 2 ^ 222 : Nat) : Int) : Int) = (665730670228170159917688500747127293830214890319680380449128857223771 : Int) * 5 * ((99 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH3)) = N3.frac (665730670228170159917688500747127293830214890319680380449128857223771) (((495 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (665730670228170159917688500747127293830214890319680380449128857223771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) = (665730670228170159917688500747127293830214890319680380449128857223771 : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH3)) = q11EdgeS001G029082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 2 3 q11EdgeS001G029082P00AtanH3 q11EdgeS001G029082P00AtanH2 q11EdgeS001G029082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d626c30858440fb7 : q11EdgeS001G029082P00AtanH1 = N3.frac (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141) (((495 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanH1_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 1 5 = q11EdgeS001G029082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH1 = N3.frac (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d626c30858440fb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH2 = N3.frac (665730670228170159917688500747127293830214890319680380449128857223771) (((495 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_95bd7aaf90872cfc
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-60710491696373100169 : Int) * (665730670228170159917688500747127293830214890319680380449128857223771 : Int) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (-40416836326908223144528433323349207973652322952241072355515547450889273181838581830917299 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH2) = N3.frac (-40416836326908223144528433323349207973652322952241072355515547450889273181838581830917299) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 296 : Nat) : Int) + (-40416836326908223144528433323349207973652322952241072355515547450889273181838581830917299 : Int) * 3) * (((495 * 2 ^ 296 : Nat) : Int) : Int) = (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141 : Int) * 3 * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH2)) = N3.frac (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141) (((495 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141 : Int) * ((495 * 2 ^ 296 : Nat) : Int) = (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141 : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH2)) = q11EdgeS001G029082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 1 4 q11EdgeS001G029082P00AtanH2 q11EdgeS001G029082P00AtanH1 q11EdgeS001G029082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_438171624d11c405 : q11EdgeS001G029082P00AtanH0 = N3.frac (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051) (((495 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanH0_exact : hsum (-q11EdgeS001G029082P00AtanDown ^ 2) 0 6 = q11EdgeS001G029082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge8 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (-60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G029082P00AtanH0 = N3.frac (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_438171624d11c405
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G029082P00AtanH1 = N3.frac (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141) (((495 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_d626c30858440fb7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-60710491696373100169 : Int) * (20966516669622479541498817728398363077869615486727726512329682836516167880627571200685368141 : Int) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (-1272887536172983730571871325376878656426761917741373152337813383479364520936602662255352310673918700905234315829 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((495 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH1) = N3.frac (-1272887536172983730571871325376878656426761917741373152337813383479364520936602662255352310673918700905234315829) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 370 : Nat) : Int) + (-1272887536172983730571871325376878656426761917741373152337813383479364520936602662255352310673918700905234315829 : Int) * 1) * (((495 * 2 ^ 370 : Nat) : Int) : Int) = (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051 : Int) * 1 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH1)) = N3.frac (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051) (((495 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051 : Int) * ((495 * 2 ^ 370 : Nat) : Int) = (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051 : Int) * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G029082P00AtanDown ^ 2)) * q11EdgeS001G029082P00AtanH1)) = q11EdgeS001G029082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G029082P00AtanDown ^ 2) 0 5 q11EdgeS001G029082P00AtanH1 q11EdgeS001G029082P00AtanH0 q11EdgeS001G029082P00AtanH1_exact hBridge33
theorem q11EdgeS001G029082P00AtanP0_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G029082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G029082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ea14b6594aafaecb : q11EdgeS001G029082P00AtanP1 = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP1_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G029082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP1 = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ea14b6594aafaecb
  have hBridge2 : q11EdgeS001G029082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP0 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60710491696373100169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (60710491696373100169 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP0 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 0 q11EdgeS001G029082P00AtanP0 q11EdgeS001G029082P00AtanP1 q11EdgeS001G029082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_73095c8561343a02 : q11EdgeS001G029082P00AtanP2 = N3.frac (3685763802015387145839840596984107828561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP2_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G029082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP2 = N3.frac (3685763802015387145839840596984107828561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73095c8561343a02
  have hBridge2 : q11EdgeS001G029082P00AtanP1 = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_ea14b6594aafaecb
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60710491696373100169 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (3685763802015387145839840596984107828561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP1 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (3685763802015387145839840596984107828561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3685763802015387145839840596984107828561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (3685763802015387145839840596984107828561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP1 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 1 q11EdgeS001G029082P00AtanP1 q11EdgeS001G029082P00AtanP2 q11EdgeS001G029082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_24b2b77a9d0c40bf : q11EdgeS001G029082P00AtanP3 = N3.frac (223764532697047708479160806993880633143489013650606332126809) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP3_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G029082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP3 = N3.frac (223764532697047708479160806993880633143489013650606332126809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_24b2b77a9d0c40bf
  have hBridge2 : q11EdgeS001G029082P00AtanP2 = N3.frac (3685763802015387145839840596984107828561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_73095c8561343a02
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3685763802015387145839840596984107828561 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (223764532697047708479160806993880633143489013650606332126809 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP2 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (223764532697047708479160806993880633143489013650606332126809) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (223764532697047708479160806993880633143489013650606332126809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (223764532697047708479160806993880633143489013650606332126809 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP2 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 2 q11EdgeS001G029082P00AtanP2 q11EdgeS001G029082P00AtanP3 q11EdgeS001G029082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3c6729e845306d72 : q11EdgeS001G029082P00AtanP4 = N3.frac (13584854804246921974305395487885286531340605385894029124192340342947046567330721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP4_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G029082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP4 = N3.frac (13584854804246921974305395487885286531340605385894029124192340342947046567330721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c6729e845306d72
  have hBridge2 : q11EdgeS001G029082P00AtanP3 = N3.frac (223764532697047708479160806993880633143489013650606332126809) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_24b2b77a9d0c40bf
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (223764532697047708479160806993880633143489013650606332126809 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (13584854804246921974305395487885286531340605385894029124192340342947046567330721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP3 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (13584854804246921974305395487885286531340605385894029124192340342947046567330721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13584854804246921974305395487885286531340605385894029124192340342947046567330721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (13584854804246921974305395487885286531340605385894029124192340342947046567330721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP3 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 3 q11EdgeS001G029082P00AtanP3 q11EdgeS001G029082P00AtanP4 q11EdgeS001G029082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4e73a1a361b54efa : q11EdgeS001G029082P00AtanP5 = N3.frac (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP5_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G029082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP5 = N3.frac (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4e73a1a361b54efa
  have hBridge2 : q11EdgeS001G029082P00AtanP4 = N3.frac (13584854804246921974305395487885286531340605385894029124192340342947046567330721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3c6729e845306d72
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13584854804246921974305395487885286531340605385894029124192340342947046567330721 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP4 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP4 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 4 q11EdgeS001G029082P00AtanP4 q11EdgeS001G029082P00AtanP5 q11EdgeS001G029082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_26e786756b52b519 : q11EdgeS001G029082P00AtanP6 = N3.frac (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanP6_exact : (q11EdgeS001G029082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G029082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G029082P00AtanP6 = N3.frac (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_26e786756b52b519
  have hBridge2 : q11EdgeS001G029082P00AtanP5 = N3.frac (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_4e73a1a361b54efa
  have hBridge3 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (7791693763 : Int) * (7791693763 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (60710491696373100169 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G029082P00AtanDown ^ 2) = (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanDown) := pow_two q11EdgeS001G029082P00AtanDown
  have hBridge10 : (q11EdgeS001G029082P00AtanDown ^ 2) = N3.frac (60710491696373100169) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (824743214789666973677932626641598713275676304885388934346300603579619546964116103188514777883991849 : Int) * (60710491696373100169 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G029082P00AtanP5 * (q11EdgeS001G029082P00AtanDown ^ 2)) = N3.frac (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G029082P00AtanP5 * (q11EdgeS001G029082P00AtanDown ^ 2)) = q11EdgeS001G029082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G029082P00AtanDown ^ 2) 5 q11EdgeS001G029082P00AtanP5 q11EdgeS001G029082P00AtanP6 q11EdgeS001G029082P00AtanP5_exact hBridge19
def q11EdgeS001G029082P00AtanSeries : QI := ⟨((2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Rat) / (6435 * 2 ^ 481)), ((2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G029082P00AtanShifted : QI := ⟨((2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Rat) / (6435 * 2 ^ 481)), ((2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Rat) / (6435 * 2 ^ 481))⟩
def q11EdgeS001G029082P00AtanPositive : QI := ⟨((1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Rat) / (122737884521484375 * 2 ^ 481)), ((1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Rat) / (122737884521484375 * 2 ^ 481))⟩
def q11EdgeS001G029082P00AtanValue : QI := ⟨((416210481831 : Rat) / 274877906944), ((832420963663 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0b2ea4b0e54acde3 : q11EdgeS001G029082P00AtanSeries.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc958b68b4ae4569 : q11EdgeS001G029082P00AtanSeries.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanSeries_exact : atser q11EdgeS001G029082P00AtanRatio = q11EdgeS001G029082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G029082P00AtanRatio q11EdgeS001G029082P00AtanDown q11EdgeS001G029082P00AtanUp q11EdgeS001G029082P00AtanH0 q11EdgeS001G029082P00AtanP6 q11EdgeS001G029082P00AtanSeries
    q11EdgeS001G029082P00AtanDown_exact q11EdgeS001G029082P00AtanUp_exact q11EdgeS001G029082P00AtanH0_exact q11EdgeS001G029082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00AtanDown = N3.frac (7791693763) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G029082P00AtanUp = N3.frac (62333550105) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G029082P00AtanH0 = N3.frac (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051) (((495 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_438171624d11c405
  have hBridge7 : q11EdgeS001G029082P00AtanP6 = N3.frac (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_26e786756b52b519
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (7791693763 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7791693763 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G029082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (7791693763 : Int) * (1189156376820227602822048053575202273779759208472907802911773834266766746129156125160624395990597641491921966319051 : Int) * (((495 * 2 ^ 407 : Nat) : Int) : Int) = (9265542324501845185148993017928193408073168260300172482421701423722962133990350172867284479425581849855118399850845744778913 : Int) * 137438953472 * ((495 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) = N3.frac (9265542324501845185148993017928193408073168260300172482421701423722962133990350172867284479425581849855118399850845744778913) (((495 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (7791693763 : Int) * (50070566093128133024899207355505202265057825648881706503303406118975615040524610750534220700334627902533700725256522481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) = N3.frac (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat)) = N3.frac (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((9265542324501845185148993017928193408073168260300172482421701423722962133990350172867284479425581849855118399850845744778913 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) - ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat))) = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((9265542324501845185148993017928193408073168260300172482421701423722962133990350172867284479425581849855118399850845744778913 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (390134517537705751249941477655533608202704532942733020486585688353878335660344601832940236348862812241097607838289822790276986003 : Int) * ((495 * 2 ^ 407 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2275274898979556203500260465072816047013251032488945386461997028960723460283615376838567416577305684954970893085754120285960529793072396939406878781 : Int) * ((495 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) + ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat))) = N3.frac (2275274898979556203500260465072816047013251032488945386461997028960723460283615376838567416577305684954970893085754120285960529793072396939406878781) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((62333550105 : Int) * 137438953472 - (7791693763 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G029082P00AtanUp - q11EdgeS001G029082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2275274898979556203500260465072816047013251032488945386461997028960723460283615376838567416577305684954970893085754120285960529793072396939406878781 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 481 : Nat) : Int)) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) + ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P00AtanUp - q11EdgeS001G029082P00AtanDown)) = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G029082P00AtanSeries.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b2ea4b0e54acde3
  have hBridge52 : q11EdgeS001G029082P00AtanSeries.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc958b68b4ae4569
  have hInt53 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) - ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat))) = q11EdgeS001G029082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanH0) + ((q11EdgeS001G029082P00AtanDown * q11EdgeS001G029082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G029082P00AtanUp - q11EdgeS001G029082P00AtanDown)) = q11EdgeS001G029082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a5c80ada614c3675 : q11EdgeS001G029082P00AtanShifted.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3724039cc658b59b : q11EdgeS001G029082P00AtanShifted.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanShifted_exact : atanS q11EdgeS001G029082P00AtanReduced = q11EdgeS001G029082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G029082P00AtanReduced q11EdgeS001G029082P00AtanRatio q11EdgeS001G029082P00AtanIndex q11EdgeS001G029082P00AtanSeries q11EdgeS001G029082P00AtanShifted
    q11EdgeS001G029082P00AtanIndex_exact q11EdgeS001G029082P00AtanRatio_exact q11EdgeS001G029082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00AtanSeries.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_0b2ea4b0e54acde3
  have hBridge5 : q11EdgeS001G029082P00AtanSeries.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_cc958b68b4ae4569
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G029082P00AtanSeries.lo) = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) + (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * 1) * (((6435 * 2 ^ 481 : Nat) : Int) : Int) = (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * 1 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G029082P00AtanSeries.hi) = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G029082P00AtanShifted.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5c80ada614c3675
  have hBridge17 : q11EdgeS001G029082P00AtanShifted.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3724039cc658b59b
  have hInt18 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G029082P00AtanSeries.lo) = q11EdgeS001G029082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) = (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G029082P00AtanSeries.hi) = q11EdgeS001G029082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G029082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3f7692488acb91bd : q11EdgeS001G029082P00AtanPositive.lo = N3.frac (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42ee9a71843a6338 : q11EdgeS001G029082P00AtanPositive.hi = N3.frac (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G029082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G029082P00AtanPositive_exact : atanP q11EdgeS001G029082P00AtanMagnitude = q11EdgeS001G029082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G029082P00AtanMagnitude q11EdgeS001G029082P00AtanReduced q11EdgeS001G029082P00AtanShifted q11EdgeS001G029082P00AtanPositive
    q11EdgeS001G029082P00AtanReduced_exact q11EdgeS001G029082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00AtanMagnitude = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (1 : Int) * 509108792500000000 < (8980252788769420413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8471143996269420412 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G029082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G029082P00AtanShifted.lo = N3.frac (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5c80ada614c3675
  have hBridge24 : q11EdgeS001G029082P00AtanShifted.hi = N3.frac (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901) (((6435 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3724039cc658b59b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2275274899016096884678715389609416818136370635446489778305925870506906190218985797299580819988274742856088616088750267368275552097777827888470435901 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Int) * 100000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P00AtanShifted.hi) = N3.frac (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 481 : Nat) : Int) - (2275274898979555817267088102744122309571188153510673265784509415655033178563783906499015112836149870344136907711570001599328769886147834565190735811 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) = (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Int) * 200000000000000000000 * ((6435 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P00AtanShifted.lo) = N3.frac (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G029082P00AtanPositive.lo = N3.frac (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f7692488acb91bd
  have hBridge46 : q11EdgeS001G029082P00AtanPositive.hi = N3.frac (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42ee9a71843a6338
  have hInt47 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G029082P00AtanShifted.hi) = q11EdgeS001G029082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) = (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G029082P00AtanShifted.lo) = q11EdgeS001G029082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G029082P00AtanValue_exact : atanI q11EdgeS001G029082P00AtanArgument = q11EdgeS001G029082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G029082P00AtanArgument q11EdgeS001G029082P00AtanMagnitude q11EdgeS001G029082P00AtanPositive q11EdgeS001G029082P00AtanValue
    q11EdgeS001G029082P00AtanMagnitude_exact q11EdgeS001G029082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00AtanArgument = N3.frac (8980252788769420413) (509108792500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (509108792500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509108792499999999 rfl
  have hInt7 : (0 : Int) * 509108792500000000 ≤ (8980252788769420413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8980252788769420413 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G029082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G029082P00AtanPositive.lo = N3.frac (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3f7692488acb91bd
  have hBridge10 : q11EdgeS001G029082P00AtanPositive.hi = N3.frac (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489) (((122737884521484375 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_42ee9a71843a6338
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1664841927324 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) ≤ (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 187135049576277910579894285739859678303043008842596291831682038024694474066561761838069350838319075569124901226317608705338646064363497422599688199138270408343552 rfl
  have hInt13 : (1160325204446404103174160398543614797984652966080572727143894540220581660901809015331173687104501552552335266443359017195722860435851506404885861123031151954091127 : Int) * 1099511627776 < ((1664841927324 : Int)+1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 579178576571313108437919517884065537513158355600194287230920006469525006039990048063136466316129274742668857233393527858237393192541871990622711800861729591656447 rfl
  have hBridge14 : (rdn q11EdgeS001G029082P00AtanPositive.lo) = N3.frac (1664841927324) 1099511627776 := root129_rdn_cert (1664841927324 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1664841927326 : Int)-1) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) < (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 187143153685830482965676161087805325870576461975759637281656278982770541661613886764609492200484825346973280198580456700775055775347433215368589058772085415870463 rfl
  have hInt17 : (1160325204447101068727682733712036135277411683878290904258311401665672220006976187594366023731416087887240765064523643777164389618844298715726501712267644133188489 : Int) * 1099511627776 ≤ (1664841927326 : Int) * ((122737884521484375 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 579170472461760536052137642536119889945624902467030941780945765511448938444937923136596324953963524964820478261130679862800983481557936197853810941227914584129536 rfl
  have hBridge18 : (rup q11EdgeS001G029082P00AtanPositive.hi) = N3.frac (1664841927326) 1099511627776 := root129_rup_cert (1664841927326 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G029082P00AtanValue.lo = N3.frac (416210481831) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G029082P00AtanValue.hi = N3.frac (832420963663) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1664841927324 : Int) * 274877906944 = (416210481831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G029082P00AtanPositive.lo) = q11EdgeS001G029082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1664841927326 : Int) * 549755813888 = (832420963663 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G029082P00AtanPositive.hi) = q11EdgeS001G029082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G029082P00 : EV := ⟨⟨((-87127419001 : Rat) / 274877906944), ((-10890927375 : Rat) / 34359738368)⟩, ⟨((842966135893 : Rat) / 1099511627776), ((421483067947 : Rat) / 549755813888)⟩, ⟨((416210481831 : Rat) / 274877906944), ((832420963663 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G029082P00AtU_exact : edge q11EdgeS001G029082P00U q11EdgeS001G029082Y = q11EdgeS001G029082P00 := by
  refine q11Edge082_exact q11EdgeS001G029082P00U q11EdgeS001G029082Y q11EdgeS001G029082P00LogArgument q11EdgeS001G029082P00AtanArgument q11EdgeS001G029082P00LogValue q11EdgeS001G029082P00AtanValue q11EdgeS001G029082P00
    q11EdgeS001G029082P00LogArgument_exact q11EdgeS001G029082P00AtanArgument_exact q11EdgeS001G029082P00LogValue_exact q11EdgeS001G029082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G029082P00U = N3.frac (26940758366308261239) (12535586291083805000) := rfl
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
  have hInt18 : (0 : Int) * 12535586291083805000 ≤ (26940758366308261239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26940758366308261239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G029082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2507117258216761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2507117258216760 rfl
  have hInt22 : (0 : Int) * 2507117258216761 ≤ (305465275500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305465275500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G029082P00LogValue.lo = N3.frac (842966135893) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G029082P00LogValue.hi = N3.frac (421483067947) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842966135893 : Int) * (1099511627776 : Int) = (842966135893 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) = N3.frac (842966135893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421483067947 : Int) * (549755813888 : Int) = (421483067947 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) = N3.frac (421483067947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G029082P00AtanValue.lo = N3.frac (416210481831) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G029082P00AtanValue.hi = N3.frac (832420963663) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842966135893 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-256545491883 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) - (1 : Rat)) = N3.frac (-256545491883) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (26940758366308261239 : Int) * (-256545491883 : Int) * (13783022888036064990781767680000 : Int) = (-6911530106785600374365718023037 : Int) * 12535586291083805000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) - (1 : Rat))) = N3.frac (-6911530106785600374365718023037) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (305465275500000 : Int) * (416210481831 : Int) * (21535973262556351548096512 : Int) = (3973057796827942482515625 : Int) * 2507117258216761 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.lo) = N3.frac (3973057796827942482515625) (21535973262556351548096512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (21535973262556351548096512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13783022888036064990781767680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6911530106785600374365718023037 : Int) * 21535973262556351548096512 + (3973057796827942482515625 : Int) * 13783022888036064990781767680000) * (13783022888036064990781767680000 : Int) = (-4368773116815717185555718023037 : Int) * 13783022888036064990781767680000 * 21535973262556351548096512 := rfl
  have hBridge57 : ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.lo)) = N3.frac (-4368773116815717185555718023037) (13783022888036064990781767680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421483067947 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128272745941 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128272745941) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12535586291083805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (26940758366308261239 : Int) * (-128272745941 : Int) * (6891511444018032495390883840000 : Int) = (-3455765053379329807999704880899 : Int) * 12535586291083805000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) - (1 : Rat))) = N3.frac (-3455765053379329807999704880899) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2507117258216761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (305465275500000 : Int) * (832420963663 : Int) * (43071946525112703096193024 : Int) = (7946115593665430754890625 : Int) * 2507117258216761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.hi) = N3.frac (7946115593665430754890625) (43071946525112703096193024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43071946525112703096193024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6891511444018032495390883840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3455765053379329807999704880899 : Int) * 43071946525112703096193024 + (7946115593665430754890625 : Int) * 6891511444018032495390883840000) * (6891511444018032495390883840000 : Int) = (-2184386558392860887217204880899 : Int) * 6891511444018032495390883840000 * 43071946525112703096193024 := rfl
  have hBridge77 : ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.hi)) = N3.frac (-2184386558392860887217204880899) (6891511444018032495390883840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13783022888036064990781767680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-348509676004 : Int) * 13783022888036064990781767680000 ≤ (-4368773116815717185555718023037 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11087177293216142173326213644288 rfl
  have hInt80 : (-4368773116815717185555718023037 : Int) * 1099511627776 < ((-348509676004 : Int)+1) * 13783022888036064990781767680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2695845594819922817455554035711 rfl
  have hBridge81 : (rdn ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.lo))) = N3.frac (-348509676004) 1099511627776 := root129_rdn_cert (-348509676004 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6891511444018032495390883840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-348509676000 : Int)-1) * 6891511444018032495390883840000 < (-2184386558392860887217204880899 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1359205968453963457275023589375 rfl
  have hInt84 : (-2184386558392860887217204880899 : Int) * 1099511627776 ≤ (-348509676000 : Int) * 6891511444018032495390883840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5532305475564069038115860250624 rfl
  have hBridge85 : (rup ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.hi))) = N3.frac (-348509676000) 1099511627776 := root129_rup_cert (-348509676000 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G029082P00.g.lo = N3.frac (-87127419001) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-348509676004 : Int) * 274877906944 = (-87127419001 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.lo))) = q11EdgeS001G029082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G029082P00.g.hi = N3.frac (-10890927375) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-348509676000 : Int) * 34359738368 = (-10890927375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G029082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G029082Y * q11EdgeS001G029082P00AtanValue.hi))) = q11EdgeS001G029082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G029082P00.l.lo = N3.frac (842966135893) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842966135893 : Int) * 1099511627776 = (842966135893 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.lo) = q11EdgeS001G029082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G029082P00.l.hi = N3.frac (421483067947) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421483067947 : Int) * 549755813888 = (421483067947 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G029082P00LogValue.hi) = q11EdgeS001G029082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G029082P00.a.lo = N3.frac (416210481831) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (416210481831 : Int) * 274877906944 = (416210481831 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G029082P00AtanValue.lo = q11EdgeS001G029082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G029082P00.a.hi = N3.frac (832420963663) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (832420963663 : Int) * 549755813888 = (832420963663 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G029082P00AtanValue.hi = q11EdgeS001G029082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G029082P00_exact : edge (q11EdgeS001G029082X - pinnedEdge 0) q11EdgeS001G029082Y = q11EdgeS001G029082P00 := by
  rw [q11EdgeS001G029082P00U_exact]
  exact q11EdgeS001G029082P00AtU_exact

end Li2Lean.P0.Q11Data
end
