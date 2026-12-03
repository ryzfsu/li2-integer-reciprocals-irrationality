/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G027.Coordinates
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
def q11EdgeS002G027082P01U : Rat := ((5069533294005296518807 : Rat) / 2517072936014286902500)
def q11EdgeS002G027082P01LogArgument : Rat := ((25923998278409497056369420373627472904703249 : Rat) / 6335656165215582447244245595583044506250000)
def q11EdgeS002G027082P01AtanArgument : Rat := ((5069533294005296518807 : Rat) / 473107238775000000000)
theorem q11EdgeS002G027082P01U_exact : q11EdgeS002G027082X - pinnedEdge 1 = q11EdgeS002G027082P01U := by
  have hBridge1 : q11EdgeS002G027082X = N3.frac (12026871290021308214489) (5034145872028573805000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5034145872028573805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12026871290021308214489 : Int) * 32 - (12 : Int) * 5034145872028573805000) * (2517072936014286902500 : Int) = (5069533294005296518807 : Int) * 5034145872028573805000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G027082X - pinnedEdge 1) = N3.frac (5069533294005296518807) (2517072936014286902500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G027082P01U = N3.frac (5069533294005296518807) (2517072936014286902500) := rfl
  have hInt9 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5069533294005296518807 : Int) * 2517072936014286902500 = (5069533294005296518807 : Int) * 2517072936014286902500 := rfl
  have hBridge12 : (q11EdgeS002G027082X - pinnedEdge 1) = q11EdgeS002G027082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G027082P01LogArgument_exact : q11EdgeS002G027082P01U ^ 2 + q11EdgeS002G027082Y ^ 2 = q11EdgeS002G027082P01LogArgument := by
  have hBridge1 : q11EdgeS002G027082P01U = N3.frac (5069533294005296518807) (2517072936014286902500) := rfl
  have hInt2 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5069533294005296518807 : Int) * (5069533294005296518807 : Int) * (6335656165215582447244245595583044506250000 : Int) = (25700167819028192192868795373627472904703249 : Int) * 2517072936014286902500 * 2517072936014286902500 := rfl
  have hBridge6 : (q11EdgeS002G027082P01U * q11EdgeS002G027082P01U) = N3.frac (25700167819028192192868795373627472904703249) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01U ^ 2) = (q11EdgeS002G027082P01U * q11EdgeS002G027082P01U) := pow_two q11EdgeS002G027082P01U
  have hBridge8 : (q11EdgeS002G027082P01U ^ 2) = N3.frac (25700167819028192192868795373627472904703249) (6335656165215582447244245595583044506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt10 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189242895510000000 : Int) * (189242895510000000 : Int) * (1013704986434493191559079295293287121 : Int) = (35812873501008778160100000000000000 : Int) * 1006829174405714761 * 1006829174405714761 := rfl
  have hBridge14 : (q11EdgeS002G027082Y * q11EdgeS002G027082Y) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G027082Y ^ 2) = (q11EdgeS002G027082Y * q11EdgeS002G027082Y) := pow_two q11EdgeS002G027082Y
  have hBridge16 : (q11EdgeS002G027082Y ^ 2) = N3.frac (35812873501008778160100000000000000) (1013704986434493191559079295293287121) := hBridge15.trans hBridge14
  have hInt17 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1013704986434493191559079295293287121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25700167819028192192868795373627472904703249 : Int) * 1013704986434493191559079295293287121 + (35812873501008778160100000000000000 : Int) * 6335656165215582447244245595583044506250000) * (6335656165215582447244245595583044506250000 : Int) = (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 * 1013704986434493191559079295293287121 := rfl
  have hBridge21 : ((q11EdgeS002G027082P01U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G027082P01LogArgument = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := rfl
  have hInt23 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 = (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 := rfl
  have hBridge26 : ((q11EdgeS002G027082P01U ^ 2) + (q11EdgeS002G027082Y ^ 2)) = q11EdgeS002G027082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G027082P01AtanArgument_exact : q11EdgeS002G027082P01U / q11EdgeS002G027082Y = q11EdgeS002G027082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G027082P01U = N3.frac (5069533294005296518807) (2517072936014286902500) := rfl
  have hBridge2 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
  have hInt3 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (189242895510000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5069533294005296518807 : Int) * 1006829174405714761 * (473107238775000000000 : Int) = (5069533294005296518807 : Int) * 2517072936014286902500 * (189242895510000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G027082P01U / q11EdgeS002G027082Y) = N3.frac (5069533294005296518807) (473107238775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G027082P01AtanArgument = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hInt10 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5069533294005296518807 : Int) * 473107238775000000000 = (5069533294005296518807 : Int) * 473107238775000000000 := rfl
  have hBridge13 : (q11EdgeS002G027082P01U / q11EdgeS002G027082Y) = q11EdgeS002G027082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G027082P01LogK : Int := 2
def q11EdgeS002G027082P01LogDown : Rat := ((1124735023581 : Rat) / 1099511627776)
def q11EdgeS002G027082P01LogUp : Rat := ((562367511791 : Rat) / 549755813888)
def q11EdgeS002G027082P01LogY : Rat := ((25223395805 : Rat) / 2224246651357)
theorem q11EdgeS002G027082P01LogK_exact : logRed q11EdgeS002G027082P01LogArgument = q11EdgeS002G027082P01LogK := by
  have hBridge1 : q11EdgeS002G027082P01LogArgument = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := rfl
  have hInt2 : (6335656165215582447244245595583044506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1652820809604813902495986316626475237859249 : Int) * 25923998278409497056369420373627472904703249 + (-6762949678039640505471501409432773826273340 : Int) * 6335656165215582447244245595583044506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G027082P01LogArgument.num = (25923998278409497056369420373627472904703249 : Int) ∧ q11EdgeS002G027082P01LogArgument.den = (6335656165215582447244245595583044506250000 : Nat) := N3.canonical hInt2 (1652820809604813902495986316626475237859249) (-6762949678039640505471501409432773826273340) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25923998278409497056369420373627472904703249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25923998278409497056369420373627472904703249 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25923998278409497056369420373627472904703249 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6335656165215582447244245595583044506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6335656165215582447244245595583044506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6335656165215582447244245595583044506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25923998278409497056369420373627472904703249 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G027082P01LogArgument / pow2z (2 : Int)) = N3.frac (25923998278409497056369420373627472904703249) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25923998278409497056369420373627472904703249 : Int) * 3 ≤ (4 : Int) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23598503808220827986799668408446293385890253 rfl
  have hBridge42 : (q11EdgeS002G027082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25342624660862329788976982382332178025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25342624660862329788976982382332178024999999 rfl
  have hInt45 : (2 : Int) * 25342624660862329788976982382332178025000000 ≤ (25923998278409497056369420373627472904703249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27086745513503831591154296356218062664109747 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G027082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G027082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G027082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25923998278409497056369420373627472904703249 : Int) - (Nat.log2 6335656165215582447244245595583044506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G027082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G027082P01LogDown_exact : rdn (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK) = q11EdgeS002G027082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogArgument = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := rfl
  have hInt10 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25923998278409497056369420373627472904703249 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK) = N3.frac (25923998278409497056369420373627472904703249) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25342624660862329788976982382332178025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1124735023581 : Int) * 25342624660862329788976982382332178025000000 ≤ (25923998278409497056369420373627472904703249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16823121746596790138157026560139226700844224 rfl
  have hInt18 : (25923998278409497056369420373627472904703249 : Int) * 1099511627776 < ((1124735023581 : Int)+1) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8519502914265539650819955822192951324155775 rfl
  have hBridge19 : (rdn (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK)) = N3.frac (1124735023581) 1099511627776 := root129_rdn_cert (1124735023581 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P01LogDown = N3.frac (1124735023581) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124735023581 : Int) * 1099511627776 = (1124735023581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK)) = q11EdgeS002G027082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P01LogUp_exact : rup (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK) = q11EdgeS002G027082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G027082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G027082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G027082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogArgument = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := rfl
  have hInt10 : (6335656165215582447244245595583044506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25342624660862329788976982382332178025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25923998278409497056369420373627472904703249 : Int) * 1 * (25342624660862329788976982382332178025000000 : Int) = (25923998278409497056369420373627472904703249 : Int) * 6335656165215582447244245595583044506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK) = N3.frac (25923998278409497056369420373627472904703249) (25342624660862329788976982382332178025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25342624660862329788976982382332178025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1124735023582 : Int)-1) * 25342624660862329788976982382332178025000000 < (25923998278409497056369420373627472904703249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16823121746596790138157026560139226700844223 rfl
  have hInt18 : (25923998278409497056369420373627472904703249 : Int) * 1099511627776 ≤ (1124735023582 : Int) * 25342624660862329788976982382332178025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8519502914265539650819955822192951324155776 rfl
  have hBridge19 : (rup (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK)) = N3.frac (1124735023582) 1099511627776 := root129_rup_cert (1124735023582 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G027082P01LogUp = N3.frac (562367511791) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1124735023582 : Int) * 549755813888 = (562367511791 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G027082P01LogArgument / pow2z q11EdgeS002G027082P01LogK)) = q11EdgeS002G027082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G027082P01LogY_exact : logCoordinate q11EdgeS002G027082P01LogDown = q11EdgeS002G027082P01LogY := by
  have hBridge1 : q11EdgeS002G027082P01LogDown = N3.frac (1124735023581) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1124735023581 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (25223395805 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G027082P01LogDown - (1 : Rat)) = N3.frac (25223395805) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1124735023581 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2224246651357 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G027082P01LogDown + (1 : Rat)) = N3.frac (2224246651357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25223395805 : Int) * 1099511627776 * (2224246651357 : Int) = (25223395805 : Int) * 1099511627776 * (2224246651357 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G027082P01LogDown - (1 : Rat)) / (q11EdgeS002G027082P01LogDown + (1 : Rat))) = N3.frac (25223395805) (2224246651357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G027082P01LogDown = ((q11EdgeS002G027082P01LogDown - (1 : Rat)) / (q11EdgeS002G027082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G027082P01LogDown = N3.frac (25223395805) (2224246651357) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt23 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25223395805 : Int) * 2224246651357 = (25223395805 : Int) * 2224246651357 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G027082P01LogDown = q11EdgeS002G027082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G027082P01LogH0 : Rat := ((2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332 : Rat) / 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557)
def q11EdgeS002G027082P01LogH1 : Rat := ((138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791 : Rat) / 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293)
def q11EdgeS002G027082P01LogH2 : Rat := ((83921029372477902678529520890401387360761685414951849258579832092804053211232 : Rat) / 419566602795514690451618136034991101847789794121122620755260450560842951506785)
def q11EdgeS002G027082P01LogH3 : Rat := ((2423318053248004683998786199505956562016322340423199 : Rat) / 16961529663362774040832300248431784909618019496183493)
def q11EdgeS002G027082P01LogH4 : Rat := ((54425730804064528233738164 : Rat) / 489780043441209963084203451)
def q11EdgeS002G027082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P01LogP1 : Rat := ((636219695935691598025 : Rat) / 4947273166072827909941449)
def q11EdgeS002G027082P01LogP2 : Rat := ((404775501496503872094574971364578183900625 : Rat) / 24475511779744262685183694442181507806086608219601)
def q11EdgeS002G027082P01LogP3 : Rat := ((257526146484322772906963986466978724854200323583403134046265625 : Rat) / 121087042653828193492530486590185022178294312877668866018834184866044141849)
def q11EdgeS002G027082P01LogP4 : Rat := ((163843206611746208397559101837221639046640046291637534912185804690027941939875390625 : Rat) / 599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201)
def q11EdgeS002G027082P01LogP5 : Rat := ((104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625 : Rat) / 2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249)
def q11EdgeS002G027082P01LogP6 : Rat := ((66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625 : Rat) / 14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801)
theorem q11EdgeS002G027082P01LogH6_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 6 0 = q11EdgeS002G027082P01LogH6 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G027082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G027082P01LogH5_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 5 1 = q11EdgeS002G027082P01LogH5 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4947273166072827909941449 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH6)) = q11EdgeS002G027082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 5 0 q11EdgeS002G027082P01LogH6 q11EdgeS002G027082P01LogH5 q11EdgeS002G027082P01LogH6_exact hBridge32
theorem q11EdgeS002G027082P01LogH4_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 4 2 = q11EdgeS002G027082P01LogH4 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH4 = N3.frac (54425730804064528233738164) (489780043441209963084203451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54420004826801107009355939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (1 : Int) * (54420004826801107009355939 : Int) = (636219695935691598025 : Int) * 4947273166072827909941449 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH5) = N3.frac (636219695935691598025) (54420004826801107009355939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54420004826801107009355939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (489780043441209963084203451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54420004826801107009355939 + (636219695935691598025 : Int) * 9) * (489780043441209963084203451 : Int) = (54425730804064528233738164 : Int) * 9 * 54420004826801107009355939 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH5)) = N3.frac (54425730804064528233738164) (489780043441209963084203451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (489780043441209963084203451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (489780043441209963084203451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54425730804064528233738164 : Int) * 489780043441209963084203451 = (54425730804064528233738164 : Int) * 489780043441209963084203451 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH5)) = q11EdgeS002G027082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 4 1 q11EdgeS002G027082P01LogH5 q11EdgeS002G027082P01LogH4 q11EdgeS002G027082P01LogH5_exact hBridge32
theorem q11EdgeS002G027082P01LogH3_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 3 3 = q11EdgeS002G027082P01LogH3 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH3 = N3.frac (2423318053248004683998786199505956562016322340423199) (16961529663362774040832300248431784909618019496183493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH4 = N3.frac (54425730804064528233738164) (489780043441209963084203451) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (489780043441209963084203451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2423075666194682005833185749775969272802574213740499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (54425730804064528233738164 : Int) * (2423075666194682005833185749775969272802574213740499 : Int) = (34626721903239737942921389998184173392589526100 : Int) * 4947273166072827909941449 * 489780043441209963084203451 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH4) = N3.frac (34626721903239737942921389998184173392589526100) (2423075666194682005833185749775969272802574213740499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2423075666194682005833185749775969272802574213740499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16961529663362774040832300248431784909618019496183493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2423075666194682005833185749775969272802574213740499 + (34626721903239737942921389998184173392589526100 : Int) * 7) * (16961529663362774040832300248431784909618019496183493 : Int) = (2423318053248004683998786199505956562016322340423199 : Int) * 7 * 2423075666194682005833185749775969272802574213740499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH4)) = N3.frac (2423318053248004683998786199505956562016322340423199) (16961529663362774040832300248431784909618019496183493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16961529663362774040832300248431784909618019496183493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16961529663362774040832300248431784909618019496183493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2423318053248004683998786199505956562016322340423199 : Int) * 16961529663362774040832300248431784909618019496183493 = (2423318053248004683998786199505956562016322340423199 : Int) * 16961529663362774040832300248431784909618019496183493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH4)) = q11EdgeS002G027082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 3 2 q11EdgeS002G027082P01LogH4 q11EdgeS002G027082P01LogH3 q11EdgeS002G027082P01LogH4_exact hBridge32
theorem q11EdgeS002G027082P01LogH2_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 2 4 = q11EdgeS002G027082P01LogH2 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH2 = N3.frac (83921029372477902678529520890401387360761685414951849258579832092804053211232) (419566602795514690451618136034991101847789794121122620755260450560842951506785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH3 = N3.frac (2423318053248004683998786199505956562016322340423199) (16961529663362774040832300248431784909618019496183493) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16961529663362774040832300248431784909618019496183493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83913320559102938090323627206998220369557958824224524151052090112168590301357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (2423318053248004683998786199505956562016322340423199 : Int) * (83913320559102938090323627206998220369557958824224524151052090112168590301357 : Int) = (1541762674992917641178736680633398240745318145465021505548396127092581975 : Int) * 4947273166072827909941449 * 16961529663362774040832300248431784909618019496183493 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH3) = N3.frac (1541762674992917641178736680633398240745318145465021505548396127092581975) (83913320559102938090323627206998220369557958824224524151052090112168590301357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83913320559102938090323627206998220369557958824224524151052090112168590301357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (419566602795514690451618136034991101847789794121122620755260450560842951506785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83913320559102938090323627206998220369557958824224524151052090112168590301357 + (1541762674992917641178736680633398240745318145465021505548396127092581975 : Int) * 5) * (419566602795514690451618136034991101847789794121122620755260450560842951506785 : Int) = (83921029372477902678529520890401387360761685414951849258579832092804053211232 : Int) * 5 * 83913320559102938090323627206998220369557958824224524151052090112168590301357 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH3)) = N3.frac (83921029372477902678529520890401387360761685414951849258579832092804053211232) (419566602795514690451618136034991101847789794121122620755260450560842951506785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (419566602795514690451618136034991101847789794121122620755260450560842951506785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (419566602795514690451618136034991101847789794121122620755260450560842951506785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83921029372477902678529520890401387360761685414951849258579832092804053211232 : Int) * 419566602795514690451618136034991101847789794121122620755260450560842951506785 = (83921029372477902678529520890401387360761685414951849258579832092804053211232 : Int) * 419566602795514690451618136034991101847789794121122620755260450560842951506785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH3)) = q11EdgeS002G027082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 2 3 q11EdgeS002G027082P01LogH3 q11EdgeS002G027082P01LogH2 q11EdgeS002G027082P01LogH3_exact hBridge32
theorem q11EdgeS002G027082P01LogH1_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 1 5 = q11EdgeS002G027082P01LogH1 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH1 = N3.frac (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791) (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH2 = N3.frac (83921029372477902678529520890401387360761685414951849258579832092804053211232) (419566602795514690451618136034991101847789794121122620755260450560842951506785) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (419566602795514690451618136034991101847789794121122620755260450560842951506785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (83921029372477902678529520890401387360761685414951849258579832092804053211232 : Int) * (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) = (10678442357993626943562109308132202870663589897130950516417653593684896192353159653330960591803360 : Int) * 4947273166072827909941449 * 419566602795514690451618136034991101847789794121122620755260450560842951506785 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH2) = N3.frac (10678442357993626943562109308132202870663589897130950516417653593684896192353159653330960591803360) (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 + (10678442357993626943562109308132202870663589897130950516417653593684896192353159653330960591803360 : Int) * 3) * (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) = (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791 : Int) * 3 * 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH2)) = N3.frac (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791) (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791 : Int) * 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 = (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791 : Int) * 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH2)) = q11EdgeS002G027082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 1 4 q11EdgeS002G027082P01LogH2 q11EdgeS002G027082P01LogH1 q11EdgeS002G027082P01LogH2_exact hBridge32
theorem q11EdgeS002G027082P01LogH0_exact : hsum (q11EdgeS002G027082P01LogY ^ 2) 0 6 = q11EdgeS002G027082P01LogH0 := by
  have hBridge1 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt2 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge6 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge8 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G027082P01LogH0 = N3.frac (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332) (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G027082P01LogH1 = N3.frac (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791) (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293) := rfl
  have hInt19 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (636219695935691598025 : Int) * (138391384801730431759804780362938614839219654269715890969114843486158376488320350678786170074970218791 : Int) * (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) = (88047324758676226764465156100655742736562974481373508636641976526364152832405637835746436770077504678011606819834673487775 : Int) * 4947273166072827909941449 * 415142119078117314398583654760891447909046972039456280055795277497694074776383992557398517343135246293 := rfl
  have hBridge23 : ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH1) = N3.frac (88047324758676226764465156100655742736562974481373508636641976526364152832405637835746436770077504678011606819834673487775) (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 + (88047324758676226764465156100655742736562974481373508636641976526364152832405637835746436770077504678011606819834673487775 : Int) * 1) * (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) = (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332 : Int) * 1 * 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH1)) = N3.frac (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332) (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332 : Int) * 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 = (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332 : Int) * 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G027082P01LogY ^ 2) * q11EdgeS002G027082P01LogH1)) = q11EdgeS002G027082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 0 5 q11EdgeS002G027082P01LogH1 q11EdgeS002G027082P01LogH0 q11EdgeS002G027082P01LogH1_exact hBridge32
theorem q11EdgeS002G027082P01LogP0_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P01LogP0 := by
  have hBridge1 : q11EdgeS002G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G027082P01LogP1_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P01LogP1 := by
  have hBridge1 : q11EdgeS002G027082P01LogP1 = N3.frac (636219695935691598025) (4947273166072827909941449) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (636219695935691598025 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 1 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP0 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (636219695935691598025 : Int) * 4947273166072827909941449 = (636219695935691598025 : Int) * 4947273166072827909941449 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP0 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 0 q11EdgeS002G027082P01LogP0 q11EdgeS002G027082P01LogP1 q11EdgeS002G027082P01LogP0_exact hBridge19
theorem q11EdgeS002G027082P01LogP2_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P01LogP2 := by
  have hBridge1 : q11EdgeS002G027082P01LogP2 = N3.frac (404775501496503872094574971364578183900625) (24475511779744262685183694442181507806086608219601) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP1 = N3.frac (636219695935691598025) (4947273166072827909941449) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24475511779744262685183694442181507806086608219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (636219695935691598025 : Int) * (636219695935691598025 : Int) * (24475511779744262685183694442181507806086608219601 : Int) = (404775501496503872094574971364578183900625 : Int) * 4947273166072827909941449 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP1 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (404775501496503872094574971364578183900625) (24475511779744262685183694442181507806086608219601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24475511779744262685183694442181507806086608219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24475511779744262685183694442181507806086608219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404775501496503872094574971364578183900625 : Int) * 24475511779744262685183694442181507806086608219601 = (404775501496503872094574971364578183900625 : Int) * 24475511779744262685183694442181507806086608219601 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP1 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 1 q11EdgeS002G027082P01LogP1 q11EdgeS002G027082P01LogP2 q11EdgeS002G027082P01LogP1_exact hBridge19
theorem q11EdgeS002G027082P01LogP3_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P01LogP3 := by
  have hBridge1 : q11EdgeS002G027082P01LogP3 = N3.frac (257526146484322772906963986466978724854200323583403134046265625) (121087042653828193492530486590185022178294312877668866018834184866044141849) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP2 = N3.frac (404775501496503872094574971364578183900625) (24475511779744262685183694442181507806086608219601) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (24475511779744262685183694442181507806086608219601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (121087042653828193492530486590185022178294312877668866018834184866044141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404775501496503872094574971364578183900625 : Int) * (636219695935691598025 : Int) * (121087042653828193492530486590185022178294312877668866018834184866044141849 : Int) = (257526146484322772906963986466978724854200323583403134046265625 : Int) * 24475511779744262685183694442181507806086608219601 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP2 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (257526146484322772906963986466978724854200323583403134046265625) (121087042653828193492530486590185022178294312877668866018834184866044141849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (121087042653828193492530486590185022178294312877668866018834184866044141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (121087042653828193492530486590185022178294312877668866018834184866044141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257526146484322772906963986466978724854200323583403134046265625 : Int) * 121087042653828193492530486590185022178294312877668866018834184866044141849 = (257526146484322772906963986466978724854200323583403134046265625 : Int) * 121087042653828193492530486590185022178294312877668866018834184866044141849 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP2 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 2 q11EdgeS002G027082P01LogP2 q11EdgeS002G027082P01LogP3 q11EdgeS002G027082P01LogP2_exact hBridge19
theorem q11EdgeS002G027082P01LogP4_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P01LogP4 := by
  have hBridge1 : q11EdgeS002G027082P01LogP4 = N3.frac (163843206611746208397559101837221639046640046291637534912185804690027941939875390625) (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP3 = N3.frac (257526146484322772906963986466978724854200323583403134046265625) (121087042653828193492530486590185022178294312877668866018834184866044141849) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (121087042653828193492530486590185022178294312877668866018834184866044141849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (257526146484322772906963986466978724854200323583403134046265625 : Int) * (636219695935691598025 : Int) * (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 : Int) = (163843206611746208397559101837221639046640046291637534912185804690027941939875390625 : Int) * 121087042653828193492530486590185022178294312877668866018834184866044141849 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP3 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (163843206611746208397559101837221639046640046291637534912185804690027941939875390625) (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163843206611746208397559101837221639046640046291637534912185804690027941939875390625 : Int) * 599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 = (163843206611746208397559101837221639046640046291637534912185804690027941939875390625 : Int) * 599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP3 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 3 q11EdgeS002G027082P01LogP3 q11EdgeS002G027082P01LogP4 q11EdgeS002G027082P01LogP3_exact hBridge19
theorem q11EdgeS002G027082P01LogP5_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P01LogP5 := by
  have hBridge1 : q11EdgeS002G027082P01LogP5 = N3.frac (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625) (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP4 = N3.frac (163843206611746208397559101837221639046640046291637534912185804690027941939875390625) (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163843206611746208397559101837221639046640046291637534912185804690027941939875390625 : Int) * (636219695935691598025 : Int) * (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 : Int) = (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625 : Int) * 599050676880400165077321291141257500590255370908306320426833012262184812087134188394514455040599201 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP4 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625) (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625 : Int) * 2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 = (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625 : Int) * 2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP4 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 4 q11EdgeS002G027082P01LogP4 q11EdgeS002G027082P01LogP5 q11EdgeS002G027082P01LogP4_exact hBridge19
theorem q11EdgeS002G027082P01LogP6_exact : (q11EdgeS002G027082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P01LogP6 := by
  have hBridge1 : q11EdgeS002G027082P01LogP6 = N3.frac (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625) (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801) := rfl
  have hBridge2 : q11EdgeS002G027082P01LogP5 = N3.frac (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625) (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249) := rfl
  have hBridge3 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hInt4 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge8 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge10 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge9.trans hBridge8
  have hInt11 : (2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104240275091653867944186545986597841349107049892111875933965004679274010398598014137067282098277353515625 : Int) * (636219695935691598025 : Int) * (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 : Int) = (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625 : Int) * 2963667338848167936775211786627828736133276617204241202668335336662080190206179216282455522919274817029048955099417786182249 * 4947273166072827909941449 := rfl
  have hBridge15 : (q11EdgeS002G027082P01LogP5 * (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625) (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625 : Int) * 14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 = (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625 : Int) * 14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 := rfl
  have hBridge19 : (q11EdgeS002G027082P01LogP5 * (q11EdgeS002G027082P01LogY ^ 2)) = q11EdgeS002G027082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01LogY ^ 2) 5 q11EdgeS002G027082P01LogP5 q11EdgeS002G027082P01LogP6 q11EdgeS002G027082P01LogP5_exact hBridge19
def q11EdgeS002G027082P01LogPositive : QI := ⟨((387296299039 : Rat) / 274877906944), ((774592598079 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082P01LogPositive_exact : logPos q11EdgeS002G027082P01LogArgument q11EdgeS002G027082P01LogK = q11EdgeS002G027082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G027082P01LogArgument q11EdgeS002G027082P01LogK q11EdgeS002G027082P01LogDown q11EdgeS002G027082P01LogUp q11EdgeS002G027082P01LogY q11EdgeS002G027082P01LogH0 q11EdgeS002G027082P01LogP6 q11EdgeS002G027082P01LogPositive
    q11EdgeS002G027082P01LogDown_exact q11EdgeS002G027082P01LogUp_exact q11EdgeS002G027082P01LogY_exact q11EdgeS002G027082P01LogH0_exact q11EdgeS002G027082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01LogDown = N3.frac (1124735023581) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G027082P01LogUp = N3.frac (562367511791) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G027082P01LogY = N3.frac (25223395805) (2224246651357) := rfl
  have hBridge7 : q11EdgeS002G027082P01LogH0 = N3.frac (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332) (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557) := rfl
  have hBridge8 : q11EdgeS002G027082P01LogP6 = N3.frac (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625) (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1124735023581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1124735023580 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G027082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2224246651357 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2224246651356 rfl
  have hInt15 : (0 : Int) * 2224246651357 ≤ (25223395805 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25223395805 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G027082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25223395805 : Int) * (2053909513146539056411986233289185969883097258697020526957793030283347935965714602521577423819827525705808937490716360497786332 : Int) * (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) = (51806572597750005585770751908464204744614171735425427325666086132107236289393014329069998413959744687711430818034842273824731478355137260 : Int) * 2224246651357 * 2053821465821780380185221768133085314140360695722539153449156388306821571812882196883741677383057448201130925883896525824298557 := rfl
  have hBridge21 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0) = N3.frac (51806572597750005585770751908464204744614171735425427325666086132107236289393014329069998413959744687711430818034842273824731478355137260) (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51806572597750005585770751908464204744614171735425427325666086132107236289393014329069998413959744687711430818034842273824731478355137260 : Int) * (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) = (103613145195500011171541503816928409489228343470850854651332172264214472578786028658139996827919489375422861636069684547649462956710274520 : Int) * 1 * 4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) = N3.frac (103613145195500011171541503816928409489228343470850854651332172264214472578786028658139996827919489375422861636069684547649462956710274520) (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (32612064322527852005551578410547257549689654456173211885293182044264390292634983853900993620509891743344084555490279863571597468448583405175442058138529836002957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25223395805 : Int) * (66319716123064870488095852347564983433692160209670598032928620452453538319999358368605277478549004452598727245078008056640625 : Int) * (32612064322527852005551578410547257549689654456173211885293182044264390292634983853900993620509891743344084555490279863571597468448583405175442058138529836002957 : Int) = (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 2224246651357 * 14662071898650008279919638037758226468477199297321478460506138459670181093838018418309319529317553492576987568381100060678272657444788062970833138801 := rfl
  have hBridge31 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) = N3.frac (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125) (32612064322527852005551578410547257549689654456173211885293182044264390292634983853900993620509891743344084555490279863571597468448583405175442058138529836002957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2224246651357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (25223395805 : Int) * (25223395805 : Int) * (4947273166072827909941449 : Int) = (636219695935691598025 : Int) * 2224246651357 * 2224246651357 := rfl
  have hBridge36 : (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) = N3.frac (636219695935691598025) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G027082P01LogY ^ 2) = (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogY) := pow_two q11EdgeS002G027082P01LogY
  have hBridge38 : (q11EdgeS002G027082P01LogY ^ 2) = N3.frac (636219695935691598025) (4947273166072827909941449) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4947273166072827909941449 - (636219695935691598025 : Int) * 1) * (4947273166072827909941449 : Int) = (4946636946376892218343424 : Int) * 1 * 4947273166072827909941449 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2)) = N3.frac (4946636946376892218343424) (4947273166072827909941449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (32612064322527852005551578410547257549689654456173211885293182044264390292634983853900993620509891743344084555490279863571597468448583405175442058138529836002957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4947273166072827909941449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32607870408638196280762000599882665411992248671518485882461879031895133695046453871719386023258712033539652510125476139561254627595391784133223969755650831941632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4946636946376892218343424 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 4947273166072827909941449 * (32607870408638196280762000599882665411992248671518485882461879031895133695046453871719386023258712033539652510125476139561254627595391784133223969755650831941632 : Int) = (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 32612064322527852005551578410547257549689654456173211885293182044264390292634983853900993620509891743344084555490279863571597468448583405175442058138529836002957 * (4946636946376892218343424 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))) = N3.frac (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125) (32607870408638196280762000599882665411992248671518485882461879031895133695046453871719386023258712033539652510125476139561254627595391784133223969755650831941632) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (32607870408638196280762000599882665411992248671518485882461879031895133695046453871719386023258712033539652510125476139561254627595391784133223969755650831941632 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * (16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 : Int) = (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 1 * 32607870408638196280762000599882665411992248671518485882461879031895133695046453871719386023258712033539652510125476139561254627595391784133223969755650831941632 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2)))) = N3.frac (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125) (16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G027082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G027082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G027082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G027082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((562367511791 : Int) * 1099511627776 - (1124735023581 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1124735023581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1124735023581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1124735023581 : Int) = (1 : Int) * 1099511627776 * (1124735023581 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) / q11EdgeS002G027082P01LogDown) = N3.frac (1) (1124735023581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103613145195500011171541503816928409489228343470850854651332172264214472578786028658139996827919489375422861636069684547649462956710274520 : Int) * 16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 - (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849) * (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) = (85422768692395622724471485274298934723409371899113306129358690952333798003105633639152168010207441877652137175661794679627153045056731015796335624825255385579205 : Int) * 4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 * 16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) = N3.frac (85422768692395622724471485274298934723409371899113306129358690952333798003105633639152168010207441877652137175661794679627153045056731015796335624825255385579205) (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G027082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((85422768692395622724471485274298934723409371899113306129358690952333798003105633639152168010207441877652137175661794679627153045056731015796335624825255385579205 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) * (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Int) = (2530335003293458881412075791491508481356138947796142328729253948353727188969131444700720249112865799070853866997464950964880713893544857432559368089542706843949967950003417938057 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogK : Rat) * L2.lo)) = N3.frac (2530335003293458881412075791491508481356138947796142328729253948353727188969131444700720249112865799070853866997464950964880713893544857432559368089542706843949967950003417938057) (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103613145195500011171541503816928409489228343470850854651332172264214472578786028658139996827919489375422861636069684547649462956710274520 : Int) * 16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 + (1672808449447305318012305224541470005106285329493993282855613016984853780418078563477369999653293936396605058141839835313625343017578125 : Int) * 4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849) * (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) = (85422768692395622724472258111802579378466293584127044288501050056156024228002312932366015012653995029948463720601634501425768276593592545800250519733729506672955 : Int) * 4568205517839220236782861873188437703497491678540996505648607673248052272184894526213384006555883752127722945317589802935782139550657191849 * 16303935204319098140381000299941332705996124335759242941230939515947566847523226935859693011629356016769826255062738069780627313797695892066611984877825415970816 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) = N3.frac (85422768692395622724472258111802579378466293584127044288501050056156024228002312932366015012653995029948463720601634501425768276593592545800250519733729506672955) (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1124735023581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((85422768692395622724472258111802579378466293584127044288501050056156024228002312932366015012653995029948463720601634501425768276593592545800250519733729506672955 : Int) * 1124735023581 + (1 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) * (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) = (85422768695744152781095395477669035783565752004496976504371467120605909962322959520907047538357828463658879987143089940800760410934246468368951238547366246138171 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 * 1124735023581 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) / q11EdgeS002G027082P01LogDown)) = N3.frac (85422768695744152781095395477669035783565752004496976504371467120605909962322959520907047538357828463658879987143089940800760410934246468368951238547366246138171) (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G027082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((85422768695744152781095395477669035783565752004496976504371467120605909962322959520907047538357828463658879987143089940800760410934246468368951238547366246138171 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496) * (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Int) = (2530335003295055584972025822899706611201287226148859044582555466608671457290200217940868152274728228418070435459290349286471741675849859855278973264893204262684394799851953162103 : Int) * 3766209032197711670428011069286447855085104721560385119424347028183887941777865422183589085686381239873829864919492494119324909487267751067387368506777671089258496 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) / q11EdgeS002G027082P01LogDown)) + ((q11EdgeS002G027082P01LogK : Rat) * L2.hi)) = N3.frac (2530335003295055584972025822899706611201287226148859044582555466608671457290200217940868152274728228418070435459290349286471741675849859855278973264893204262684394799851953162103) (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1549185196156 : Int) * 1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 ≤ (2530335003293458881412075791491508481356138947796142328729253948353727188969131444700720249112865799070853866997464950964880713893544857432559368089542706843949967950003417938057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535677883319141034039165341436783641116816258763732203700165982789976149290645863556484713717586302535107664038000883675249279707973912315796958371059957123287841836689608671232 rfl
  have hInt114 : (2530335003293458881412075791491508481356138947796142328729253948353727188969131444700720249112865799070853866997464950964880713893544857432559368089542706843949967950003417938057 : Int) * 1099511627776 < ((1549185196156 : Int)+1) * 1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260190528792957502656320283489996990465970645361665058598583477518045368357033189837636974021967740220891836675105507334713235878529951527828762848373670524712158163310391328767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogK : Rat) * L2.lo))) = N3.frac (1549185196156) 1099511627776 := root129_rdn_cert (1549185196156 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1549185196158 : Int)-1) * 1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 < (2530335003295055584972025822899706611201287226148859044582555466608671457290200217940868152274728228418070435459290349286471741675849859855278973264893204262684394799851953162103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1495403601483435532193930973667993357213529474306752101627367944341592092961417570654939921313914544037696388197023775744299347233526779649830565355602273002650745076779925372927 rfl
  have hInt118 : (2530335003295055584972025822899706611201287226148859044582555466608671457290200217940868152274728228418070435459290349286471741675849859855278973264893204262684394799851953162103 : Int) * 1099511627776 ≤ (1549185196158 : Int) * 1795868412112098536695485624926780631582786904125397262298749460308021517647679053394121687739554042755999500713106391009962515586503863843625721219433627648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300464810628663004501554651258787274369257429818645160671381515966429424686261482739181766425639498718303112516082615265663168352977084193795155863831354645349254923220074627072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) / q11EdgeS002G027082P01LogDown)) + ((q11EdgeS002G027082P01LogK : Rat) * L2.hi))) = N3.frac (1549185196158) 1099511627776 := root129_rup_cert (1549185196158 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G027082P01LogPositive.lo = N3.frac (387296299039) (274877906944) := rfl
  have hBridge121 : q11EdgeS002G027082P01LogPositive.hi = N3.frac (774592598079) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1549185196156 : Int) * 274877906944 = (387296299039 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogK : Rat) * L2.lo))) = q11EdgeS002G027082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1549185196158 : Int) * 549755813888 = (774592598079 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G027082P01LogY * q11EdgeS002G027082P01LogP6) / ((1 : Rat) - (q11EdgeS002G027082P01LogY ^ 2))))) + ((q11EdgeS002G027082P01LogUp - q11EdgeS002G027082P01LogDown) / q11EdgeS002G027082P01LogDown)) + ((q11EdgeS002G027082P01LogK : Rat) * L2.hi))) = q11EdgeS002G027082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G027082P01LogValue : QI := ⟨((387296299039 : Rat) / 274877906944), ((774592598079 : Rat) / 549755813888)⟩
theorem q11EdgeS002G027082P01LogValue_exact : logI q11EdgeS002G027082P01LogArgument = q11EdgeS002G027082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G027082P01LogArgument q11EdgeS002G027082P01LogK q11EdgeS002G027082P01LogPositive q11EdgeS002G027082P01LogValue q11EdgeS002G027082P01LogK_exact q11EdgeS002G027082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01LogArgument = N3.frac (25923998278409497056369420373627472904703249) (6335656165215582447244245595583044506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6335656165215582447244245595583044506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6335656165215582447244245595583044506249999 rfl
  have hInt7 : (0 : Int) * 6335656165215582447244245595583044506250000 < (25923998278409497056369420373627472904703249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25923998278409497056369420373627472904703248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G027082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P01LogPositive.lo = N3.frac (387296299039) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G027082P01LogPositive.hi = N3.frac (774592598079) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G027082P01LogValue.lo = N3.frac (387296299039) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G027082P01LogValue.hi = N3.frac (774592598079) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (387296299039 : Int) * 274877906944 = (387296299039 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G027082P01LogPositive.lo = q11EdgeS002G027082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (774592598079 : Int) * 549755813888 = (774592598079 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G027082P01LogPositive.hi = q11EdgeS002G027082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G027082P01AtanMagnitude : Rat := ((5069533294005296518807 : Rat) / 473107238775000000000)
def q11EdgeS002G027082P01AtanReduced : Rat := ((473107238775000000000 : Rat) / 5069533294005296518807)
def q11EdgeS002G027082P01AtanRatio : Rat := ((473107238775000000000 : Rat) / 5069533294005296518807)
def q11EdgeS002G027082P01AtanDown : Rat := ((51305207013 : Rat) / 549755813888)
def q11EdgeS002G027082P01AtanUp : Rat := ((102610414027 : Rat) / 1099511627776)
def q11EdgeS002G027082P01AtanIndex : Nat := 0
theorem q11EdgeS002G027082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G027082P01AtanArgument = q11EdgeS002G027082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G027082P01AtanArgument = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt5 : (0 : Int) * 473107238775000000000 ≤ (5069533294005296518807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069533294005296518807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G027082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G027082P01AtanMagnitude = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hInt8 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069533294005296518807 : Int) * 473107238775000000000 = (5069533294005296518807 : Int) * 473107238775000000000 := rfl
  have hBridge11 : q11EdgeS002G027082P01AtanArgument = q11EdgeS002G027082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G027082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G027082P01AtanMagnitude = q11EdgeS002G027082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G027082P01AtanMagnitude = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt5 : (1 : Int) * 473107238775000000000 < (5069533294005296518807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4596426055230296518806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (473107238775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 473107238775000000000 * (5069533294005296518807 : Int) = (473107238775000000000 : Int) * 1 * (5069533294005296518807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G027082P01AtanMagnitude) = N3.frac (473107238775000000000) (5069533294005296518807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G027082P01AtanReduced = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hInt14 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (473107238775000000000 : Int) * 5069533294005296518807 = (473107238775000000000 : Int) * 5069533294005296518807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G027082P01AtanMagnitude) = q11EdgeS002G027082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G027082P01AtanIndex_exact : atIdx q11EdgeS002G027082P01AtanReduced = q11EdgeS002G027082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G027082P01AtanReduced = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5069533294005296518807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5069533294005296518806 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (473107238775000000000 : Int) * 8 < (1 : Int) * 5069533294005296518807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284675383805296518806 rfl
  have hBridge13 : q11EdgeS002G027082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G027082P01AtanIndex]
theorem q11EdgeS002G027082P01AtanRatio_exact : (q11EdgeS002G027082P01AtanReduced - (q11EdgeS002G027082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G027082P01AtanReduced * ((q11EdgeS002G027082P01AtanIndex : Rat) / 4)) = q11EdgeS002G027082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G027082P01AtanReduced = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G027082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G027082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G027082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((473107238775000000000 : Int) * 1 - (0 : Int) * 5069533294005296518807) * (5069533294005296518807 : Int) = (473107238775000000000 : Int) * 5069533294005296518807 * 1 := rfl
  have hBridge16 : (q11EdgeS002G027082P01AtanReduced - ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (473107238775000000000) (5069533294005296518807) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (473107238775000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5069533294005296518807 * 1 := rfl
  have hBridge22 : (q11EdgeS002G027082P01AtanReduced * ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G027082P01AtanReduced * ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (473107238775000000000 : Int) * 1 * (5069533294005296518807 : Int) = (473107238775000000000 : Int) * 5069533294005296518807 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P01AtanReduced - ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P01AtanReduced * ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (473107238775000000000) (5069533294005296518807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G027082P01AtanRatio = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hInt35 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5069533294005296518807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (473107238775000000000 : Int) * 5069533294005296518807 = (473107238775000000000 : Int) * 5069533294005296518807 := rfl
  have hBridge38 : ((q11EdgeS002G027082P01AtanReduced - ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G027082P01AtanReduced * ((q11EdgeS002G027082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G027082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G027082P01AtanDown_exact : rdn q11EdgeS002G027082P01AtanRatio = q11EdgeS002G027082P01AtanDown := by
  have hBridge1 : q11EdgeS002G027082P01AtanRatio = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hInt2 : 0 < (5069533294005296518807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (102610414026 : Int) * 5069533294005296518807 ≤ (473107238775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1633894582717234413018 rfl
  have hInt4 : (473107238775000000000 : Int) * 1099511627776 < ((102610414026 : Int)+1) * 5069533294005296518807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3435638711288062105788 rfl
  have hBridge5 : (rdn q11EdgeS002G027082P01AtanRatio) = N3.frac (102610414026) 1099511627776 := root129_rdn_cert (102610414026 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102610414026 : Int) * 549755813888 = (51305207013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G027082P01AtanRatio) = q11EdgeS002G027082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G027082P01AtanUp_exact : rup q11EdgeS002G027082P01AtanRatio = q11EdgeS002G027082P01AtanUp := by
  have hBridge1 : q11EdgeS002G027082P01AtanRatio = N3.frac (473107238775000000000) (5069533294005296518807) := rfl
  have hInt2 : 0 < (5069533294005296518807 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((102610414027 : Int)-1) * 5069533294005296518807 < (473107238775000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1633894582717234413017 rfl
  have hInt4 : (473107238775000000000 : Int) * 1099511627776 ≤ (102610414027 : Int) * 5069533294005296518807 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3435638711288062105789 rfl
  have hBridge5 : (rup q11EdgeS002G027082P01AtanRatio) = N3.frac (102610414027) 1099511627776 := root129_rup_cert (102610414027 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G027082P01AtanUp = N3.frac (102610414027) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (102610414027 : Int) * 1099511627776 = (102610414027 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G027082P01AtanRatio) = q11EdgeS002G027082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G027082P01AtanH0 : Rat := ((968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733 : Rat) / (385 * 2 ^ 390))
def q11EdgeS002G027082P01AtanH1 : Rat := ((3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS002G027082P01AtanH2 : Rat := ((2112602752208274198194579796392185152410699506518422167212552547277791493 : Rat) / (385 * 2 ^ 234))
def q11EdgeS002G027082P01AtanH3 : Rat := ((998024580933782393409585813538742116845361848215 : Rat) / (77 * 2 ^ 156))
def q11EdgeS002G027082P01AtanH4 : Rat := ((3300855985540409171002463 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G027082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G027082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G027082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G027082P01AtanP1 : Rat := ((2632224266646784382169 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G027082P01AtanP2 : Rat := ((6928604589924201847648449062925735045144561 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G027082P01AtanP3 : Rat := ((18237641135598776443049705155269831134391607486821242209675732809 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G027082P01AtanP4 : Rat := ((48005561563518717247412795127436802252676708318300585204634355843512366392701387882721 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G027082P01AtanP5 : Rat := ((126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G027082P01AtanP6 : Rat := ((332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G027082P01AtanH6_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 6 0 = q11EdgeS002G027082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G027082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G027082P01AtanH5_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 5 1 = q11EdgeS002G027082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2632224266646784382169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH6)) = q11EdgeS002G027082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 5 0 q11EdgeS002G027082P01AtanH6 q11EdgeS002G027082P01AtanH5 q11EdgeS002G027082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fe24599a0b1a7ca6 : q11EdgeS002G027082P01AtanH4 = N3.frac (3300855985540409171002463) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanH4_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 4 2 = q11EdgeS002G027082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH4 = N3.frac (3300855985540409171002463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe24599a0b1a7ca6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2632224266646784382169 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2632224266646784382169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH5) = N3.frac (-2632224266646784382169) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2632224266646784382169 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3300855985540409171002463 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH5)) = N3.frac (3300855985540409171002463) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3300855985540409171002463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3300855985540409171002463 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH5)) = q11EdgeS002G027082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 4 1 q11EdgeS002G027082P01AtanH5 q11EdgeS002G027082P01AtanH4 q11EdgeS002G027082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d445ade658833e67 : q11EdgeS002G027082P01AtanH3 = N3.frac (998024580933782393409585813538742116845361848215) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanH3_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 3 3 = q11EdgeS002G027082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH3 = N3.frac (998024580933782393409585813538742116845361848215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d445ade658833e67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH4 = N3.frac (3300855985540409171002463) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fe24599a0b1a7ca6
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2632224266646784382169 : Int) * (3300855985540409171002463 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-965399247316194693635358421957494166870253583 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH4) = N3.frac (-965399247316194693635358421957494166870253583) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-965399247316194693635358421957494166870253583 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (998024580933782393409585813538742116845361848215 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH4)) = N3.frac (998024580933782393409585813538742116845361848215) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (998024580933782393409585813538742116845361848215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (998024580933782393409585813538742116845361848215 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH4)) = q11EdgeS002G027082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 3 2 q11EdgeS002G027082P01AtanH4 q11EdgeS002G027082P01AtanH3 q11EdgeS002G027082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_dec9bbca64f52a4d : q11EdgeS002G027082P01AtanH2 = N3.frac (2112602752208274198194579796392185152410699506518422167212552547277791493) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanH2_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 2 4 = q11EdgeS002G027082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH2 = N3.frac (2112602752208274198194579796392185152410699506518422167212552547277791493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dec9bbca64f52a4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH3 = N3.frac (998024580933782393409585813538742116845361848215) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d445ade658833e67
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-2632224266646784382169 : Int) * (998024580933782393409585813538742116845361848215 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-2627024520643889667065001837827737388848411382011378355500982730478335 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH3) = N3.frac (-2627024520643889667065001837827737388848411382011378355500982730478335) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-2627024520643889667065001837827737388848411382011378355500982730478335 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2112602752208274198194579796392185152410699506518422167212552547277791493 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH3)) = N3.frac (2112602752208274198194579796392185152410699506518422167212552547277791493) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2112602752208274198194579796392185152410699506518422167212552547277791493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2112602752208274198194579796392185152410699506518422167212552547277791493 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH3)) = q11EdgeS002G027082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 2 3 q11EdgeS002G027082P01AtanH3 q11EdgeS002G027082P01AtanH2 q11EdgeS002G027082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9dabb6fb0390d5e8 : q11EdgeS002G027082P01AtanH1 = N3.frac (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanH1_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 1 5 = q11EdgeS002G027082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH1 = N3.frac (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dabb6fb0390d5e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH2 = N3.frac (2112602752208274198194579796392185152410699506518422167212552547277791493) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_dec9bbca64f52a4d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2632224266646784382169 : Int) * (2112602752208274198194579796392185152410699506518422167212552547277791493 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-5560844230147402896325023957425874159794440928113825385837821264381999818955482671614809088317 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH2) = N3.frac (-5560844230147402896325023957425874159794440928113825385837821264381999818955482671614809088317) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-5560844230147402896325023957425874159794440928113825385837821264381999818955482671614809088317 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH2)) = N3.frac (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH2)) = q11EdgeS002G027082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 1 4 q11EdgeS002G027082P01AtanH2 q11EdgeS002G027082P01AtanH1 q11EdgeS002G027082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_249ed63571c6855a : q11EdgeS002G027082P01AtanH0 = N3.frac (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanH0_exact : hsum (-q11EdgeS002G027082P01AtanDown ^ 2) 0 6 = q11EdgeS002G027082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge8 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (-2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G027082P01AtanH0 = N3.frac (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_249ed63571c6855a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G027082P01AtanH1 = N3.frac (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9dabb6fb0390d5e8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-2632224266646784382169 : Int) * (3195641720549988969912913040921775362372340275291093353645654579220739135017925004168125898792009 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-2803881894780187662832172793282345435848343630613645444742065580081685280807634655951193410368214745314397121499762507 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH1) = N3.frac (-2803881894780187662832172793282345435848343630613645444742065580081685280807634655951193410368214745314397121499762507) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-2803881894780187662832172793282345435848343630613645444742065580081685280807634655951193410368214745314397121499762507 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH1)) = N3.frac (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G027082P01AtanDown ^ 2)) * q11EdgeS002G027082P01AtanH1)) = q11EdgeS002G027082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G027082P01AtanDown ^ 2) 0 5 q11EdgeS002G027082P01AtanH1 q11EdgeS002G027082P01AtanH0 q11EdgeS002G027082P01AtanH1_exact hBridge33
theorem q11EdgeS002G027082P01AtanP0_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G027082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G027082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d90c49f32350df71 : q11EdgeS002G027082P01AtanP1 = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP1_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G027082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP1 = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d90c49f32350df71
  have hBridge2 : q11EdgeS002G027082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP0 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2632224266646784382169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2632224266646784382169 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP0 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 0 q11EdgeS002G027082P01AtanP0 q11EdgeS002G027082P01AtanP1 q11EdgeS002G027082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9a29dfe38e346ea5 : q11EdgeS002G027082P01AtanP2 = N3.frac (6928604589924201847648449062925735045144561) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP2_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G027082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP2 = N3.frac (6928604589924201847648449062925735045144561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a29dfe38e346ea5
  have hBridge2 : q11EdgeS002G027082P01AtanP1 = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d90c49f32350df71
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2632224266646784382169 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (6928604589924201847648449062925735045144561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP1 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (6928604589924201847648449062925735045144561) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6928604589924201847648449062925735045144561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (6928604589924201847648449062925735045144561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP1 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 1 q11EdgeS002G027082P01AtanP1 q11EdgeS002G027082P01AtanP2 q11EdgeS002G027082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0524d3b5fb88a5e6 : q11EdgeS002G027082P01AtanP3 = N3.frac (18237641135598776443049705155269831134391607486821242209675732809) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP3_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G027082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP3 = N3.frac (18237641135598776443049705155269831134391607486821242209675732809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0524d3b5fb88a5e6
  have hBridge2 : q11EdgeS002G027082P01AtanP2 = N3.frac (6928604589924201847648449062925735045144561) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9a29dfe38e346ea5
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6928604589924201847648449062925735045144561 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18237641135598776443049705155269831134391607486821242209675732809 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP2 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (18237641135598776443049705155269831134391607486821242209675732809) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18237641135598776443049705155269831134391607486821242209675732809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18237641135598776443049705155269831134391607486821242209675732809 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP2 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 2 q11EdgeS002G027082P01AtanP2 q11EdgeS002G027082P01AtanP3 q11EdgeS002G027082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1aa7397ae751df4f : q11EdgeS002G027082P01AtanP4 = N3.frac (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP4_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G027082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP4 = N3.frac (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1aa7397ae751df4f
  have hBridge2 : q11EdgeS002G027082P01AtanP3 = N3.frac (18237641135598776443049705155269831134391607486821242209675732809) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_0524d3b5fb88a5e6
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18237641135598776443049705155269831134391607486821242209675732809 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP3 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP3 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 3 q11EdgeS002G027082P01AtanP3 q11EdgeS002G027082P01AtanP4 q11EdgeS002G027082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8b3854c9b1001888 : q11EdgeS002G027082P01AtanP5 = N3.frac (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP5_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G027082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP5 = N3.frac (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b3854c9b1001888
  have hBridge2 : q11EdgeS002G027082P01AtanP4 = N3.frac (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1aa7397ae751df4f
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48005561563518717247412795127436802252676708318300585204634355843512366392701387882721 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP4 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP4 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 4 q11EdgeS002G027082P01AtanP4 q11EdgeS002G027082P01AtanP5 q11EdgeS002G027082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3f916ba5bcd873d2 : q11EdgeS002G027082P01AtanP6 = N3.frac (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanP6_exact : (q11EdgeS002G027082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G027082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G027082P01AtanP6 = N3.frac (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3f916ba5bcd873d2
  have hBridge2 : q11EdgeS002G027082P01AtanP5 = N3.frac (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8b3854c9b1001888
  have hBridge3 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (51305207013 : Int) * (51305207013 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2632224266646784382169 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G027082P01AtanDown ^ 2) = (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanDown) := pow_two q11EdgeS002G027082P01AtanDown
  have hBridge10 : (q11EdgeS002G027082P01AtanDown ^ 2) = N3.frac (2632224266646784382169) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126361404081500115360369032237861002281143680854025384473787794106182723769748919220991104700420525015601849 : Int) * (2632224266646784382169 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G027082P01AtanP5 * (q11EdgeS002G027082P01AtanDown ^ 2)) = N3.frac (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G027082P01AtanP5 * (q11EdgeS002G027082P01AtanDown ^ 2)) = q11EdgeS002G027082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G027082P01AtanDown ^ 2) 5 q11EdgeS002G027082P01AtanP5 q11EdgeS002G027082P01AtanP6 q11EdgeS002G027082P01AtanP5_exact hBridge19
def q11EdgeS002G027082P01AtanSeries : QI := ⟨((195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Rat) / (5005 * 2 ^ 507)), ((195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G027082P01AtanShifted : QI := ⟨((195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Rat) / (5005 * 2 ^ 507)), ((195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS002G027082P01AtanPositive : QI := ⟨((59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Rat) / (95462799072265625 * 2 ^ 507)), ((59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS002G027082P01AtanValue : QI := ⟨((12693709011 : Rat) / 8589934592), ((812397376705 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_519840845c2b7aaa : q11EdgeS002G027082P01AtanSeries.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cad30b560f63dd2e : q11EdgeS002G027082P01AtanSeries.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanSeries_exact : atser q11EdgeS002G027082P01AtanRatio = q11EdgeS002G027082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G027082P01AtanRatio q11EdgeS002G027082P01AtanDown q11EdgeS002G027082P01AtanUp q11EdgeS002G027082P01AtanH0 q11EdgeS002G027082P01AtanP6 q11EdgeS002G027082P01AtanSeries
    q11EdgeS002G027082P01AtanDown_exact q11EdgeS002G027082P01AtanUp_exact q11EdgeS002G027082P01AtanH0_exact q11EdgeS002G027082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01AtanDown = N3.frac (51305207013) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G027082P01AtanUp = N3.frac (102610414027) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G027082P01AtanH0 = N3.frac (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_249ed63571c6855a
  have hBridge7 : q11EdgeS002G027082P01AtanP6 = N3.frac (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3f916ba5bcd873d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (51305207013 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51305207013 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G027082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (51305207013 : Int) * (968061550784379780127723375274256298721316431993654960453503883900532899168883634809296327109996106644160916559660183733 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (49666598264318417146264271348844805055516306739313004048561345124716358292876630531998840839238914273002700551777185491355180119529 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) = N3.frac (49666598264318417146264271348844805055516306739313004048561345124716358292876630531998840839238914273002700551777185491355180119529) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (51305207013 : Int) * (332611554190884628002223108407492525443313122787033836051773195154427469722888874477205247693197786780033496638970484991159030481 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) = N3.frac (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat)) = N3.frac (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((49666598264318417146264271348844805055516306739313004048561345124716358292876630531998840839238914273002700551777185491355180119529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) - ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat))) = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((49666598264318417146264271348844805055516306739313004048561345124716358292876630531998840839238914273002700551777185491355180119529 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (17064704642679003557253553201058744778119349361168258470871726363122349837626603449447587382589453162703053240136620455668423533632081963253 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (195140507296031968899012728589973273451278596318837685560161726950832072553691245902272241200619826145931185653696074334435118023238032332475538550743013493 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) + ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat))) = N3.frac (195140507296031968899012728589973273451278596318837685560161726950832072553691245902272241200619826145931185653696074334435118023238032332475538550743013493) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((102610414027 : Int) * 549755813888 - (51305207013 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G027082P01AtanUp - q11EdgeS002G027082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((195140507296031968899012728589973273451278596318837685560161726950832072553691245902272241200619826145931185653696074334435118023238032332475538550743013493 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) + ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P01AtanUp - q11EdgeS002G027082P01AtanDown)) = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G027082P01AtanSeries.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_519840845c2b7aaa
  have hBridge52 : q11EdgeS002G027082P01AtanSeries.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cad30b560f63dd2e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) - ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat))) = q11EdgeS002G027082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanH0) + ((q11EdgeS002G027082P01AtanDown * q11EdgeS002G027082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G027082P01AtanUp - q11EdgeS002G027082P01AtanDown)) = q11EdgeS002G027082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e301247908f00689 : q11EdgeS002G027082P01AtanShifted.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a216e45a4f95d7dd : q11EdgeS002G027082P01AtanShifted.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanShifted_exact : atanS q11EdgeS002G027082P01AtanReduced = q11EdgeS002G027082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G027082P01AtanReduced q11EdgeS002G027082P01AtanRatio q11EdgeS002G027082P01AtanIndex q11EdgeS002G027082P01AtanSeries q11EdgeS002G027082P01AtanShifted
    q11EdgeS002G027082P01AtanIndex_exact q11EdgeS002G027082P01AtanRatio_exact q11EdgeS002G027082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01AtanSeries.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_519840845c2b7aaa
  have hBridge5 : q11EdgeS002G027082P01AtanSeries.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cad30b560f63dd2e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G027082P01AtanSeries.lo) = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G027082P01AtanSeries.hi) = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G027082P01AtanShifted.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e301247908f00689
  have hBridge17 : q11EdgeS002G027082P01AtanShifted.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a216e45a4f95d7dd
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G027082P01AtanSeries.lo) = q11EdgeS002G027082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G027082P01AtanSeries.hi) = q11EdgeS002G027082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G027082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eebbbfa081b127f2 : q11EdgeS002G027082P01AtanPositive.lo = N3.frac (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_15a86ce459fa0c2a : q11EdgeS002G027082P01AtanPositive.hi = N3.frac (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G027082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G027082P01AtanPositive_exact : atanP q11EdgeS002G027082P01AtanMagnitude = q11EdgeS002G027082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G027082P01AtanMagnitude q11EdgeS002G027082P01AtanReduced q11EdgeS002G027082P01AtanShifted q11EdgeS002G027082P01AtanPositive
    q11EdgeS002G027082P01AtanReduced_exact q11EdgeS002G027082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01AtanMagnitude = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt7 : (1 : Int) * 473107238775000000000 < (5069533294005296518807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4596426055230296518806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G027082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G027082P01AtanShifted.lo = N3.frac (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e301247908f00689
  have hBridge24 : q11EdgeS002G027082P01AtanShifted.hi = N3.frac (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a216e45a4f95d7dd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (195140507297939238368535621792862054473631476855980231178330450169832326531099081052759659038596160624182257103360983244379287963129599363514947470171478133 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P01AtanShifted.hi) = N3.frac (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (195140507296018829076437865757234188215313781085358533661153627391809501324391641692897268715963751503646591774760792983440212825487167646354641847631308683 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P01AtanShifted.lo) = N3.frac (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G027082P01AtanPositive.lo = N3.frac (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eebbbfa081b127f2
  have hBridge46 : q11EdgeS002G027082P01AtanPositive.hi = N3.frac (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15a86ce459fa0c2a
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G027082P01AtanShifted.hi) = q11EdgeS002G027082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G027082P01AtanShifted.lo) = q11EdgeS002G027082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G027082P01AtanValue_exact : atanI q11EdgeS002G027082P01AtanArgument = q11EdgeS002G027082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G027082P01AtanArgument q11EdgeS002G027082P01AtanMagnitude q11EdgeS002G027082P01AtanPositive q11EdgeS002G027082P01AtanValue
    q11EdgeS002G027082P01AtanMagnitude_exact q11EdgeS002G027082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01AtanArgument = N3.frac (5069533294005296518807) (473107238775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (473107238775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 473107238774999999999 rfl
  have hInt7 : (0 : Int) * 473107238775000000000 ≤ (5069533294005296518807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069533294005296518807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G027082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G027082P01AtanPositive.lo = N3.frac (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eebbbfa081b127f2
  have hBridge10 : q11EdgeS002G027082P01AtanPositive.hi = N3.frac (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_15a86ce459fa0c2a
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1624794753408 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8101596584448191184353699472799232469021774566927870359349222590460495569083974121658399540684234337698354958076101147734254507528279812312952650184371749133473697234944 rfl
  have hInt13 : (59107235477761126465370558097695141971602950011632800448717302378786847895678470157759303372083219664436565024793419544740634079234421386399710551158234967775685410514719 : Int) * 1099511627776 < ((1624794753408 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 31896743241040554077892429513094648773273863715409872002378983701827467446065918815819058496647675590378275544996257630100541315255305129659482116868428250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS002G027082P01AtanPositive.lo) = N3.frac (1624794753408) 1099511627776 := root129_rdn_cert (1624794753408 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1624794753410 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8377158856266577227701770670840320830409665735588761957572614450865184762706716333666680684438270971334898821125530846962383134451478959161055841799943023354471207927807 rfl
  have hInt17 : (59107235477797755365947780556169125505392469226405975938554131956803281045786432160897805990859080692244520882801585408867312457611188204191020486512619381323743385131233 : Int) * 1099511627776 ≤ (1624794753410 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31621180969222168034544358315053560411885972546748980404155591841422778252443176603810777352893638956741731681946827930872412688332105982811378925252856976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS002G027082P01AtanPositive.hi) = N3.frac (1624794753410) 1099511627776 := root129_rup_cert (1624794753410 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G027082P01AtanValue.lo = N3.frac (12693709011) (8589934592) := rfl
  have hBridge20 : q11EdgeS002G027082P01AtanValue.hi = N3.frac (812397376705) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1624794753408 : Int) * 8589934592 = (12693709011 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G027082P01AtanPositive.lo) = q11EdgeS002G027082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1624794753410 : Int) * 549755813888 = (812397376705 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G027082P01AtanPositive.hi) = q11EdgeS002G027082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G027082P01 : EV := ⟨⟨((-43626352011 : Rat) / 137438953472), ((-87252704021 : Rat) / 274877906944)⟩, ⟨((387296299039 : Rat) / 549755813888), ((774592598079 : Rat) / 1099511627776)⟩, ⟨((12693709011 : Rat) / 8589934592), ((812397376705 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G027082P01AtU_exact : edge q11EdgeS002G027082P01U q11EdgeS002G027082Y = q11EdgeS002G027082P01 := by
  refine q11Edge082_exact q11EdgeS002G027082P01U q11EdgeS002G027082Y q11EdgeS002G027082P01LogArgument q11EdgeS002G027082P01AtanArgument q11EdgeS002G027082P01LogValue q11EdgeS002G027082P01AtanValue q11EdgeS002G027082P01
    q11EdgeS002G027082P01LogArgument_exact q11EdgeS002G027082P01AtanArgument_exact q11EdgeS002G027082P01LogValue_exact q11EdgeS002G027082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G027082P01U = N3.frac (5069533294005296518807) (2517072936014286902500) := rfl
  have hBridge5 : q11EdgeS002G027082Y = N3.frac (189242895510000000) (1006829174405714761) := rfl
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
  have hInt17 : 0 < (2517072936014286902500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2517072936014286902499 rfl
  have hInt18 : (0 : Int) * 2517072936014286902500 ≤ (5069533294005296518807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5069533294005296518807 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G027082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006829174405714761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006829174405714760 rfl
  have hInt22 : (0 : Int) * 1006829174405714761 ≤ (189242895510000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189242895510000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G027082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G027082P01LogValue.lo = N3.frac (387296299039) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G027082P01LogValue.hi = N3.frac (774592598079) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (387296299039 : Int) * (549755813888 : Int) = (387296299039 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) = N3.frac (387296299039) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (774592598079 : Int) * (1099511627776 : Int) = (774592598079 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) = N3.frac (774592598079) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G027082P01AtanValue.lo = N3.frac (12693709011) (8589934592) := rfl
  have hBridge37 : q11EdgeS002G027082P01AtanValue.hi = N3.frac (812397376705) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((387296299039 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162459514849 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) - (1 : Rat)) = N3.frac (-162459514849) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5069533294005296518807 : Int) * (-162459514849 : Int) * (1383775480553992042879826001920000 : Int) = (-823593919454953352481773824265143 : Int) * 2517072936014286902500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) - (1 : Rat))) = N3.frac (-823593919454953352481773824265143) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (67567162136425392718741504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (189242895510000000 : Int) * (12693709011 : Int) * (67567162136425392718741504 : Int) = (18767142562523581567265625 : Int) * 1006829174405714761 * 8589934592 := rfl
  have hBridge52 : (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.lo) = N3.frac (18767142562523581567265625) (67567162136425392718741504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (67567162136425392718741504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1383775480553992042879826001920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-823593919454953352481773824265143 : Int) * 67567162136425392718741504 + (18767142562523581567265625 : Int) * 1383775480553992042879826001920000) * (1383775480553992042879826001920000 : Int) = (-439242839774470401984173824265143 : Int) * 1383775480553992042879826001920000 * 67567162136425392718741504 := rfl
  have hBridge57 : ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.lo)) = N3.frac (-439242839774470401984173824265143) (1383775480553992042879826001920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((774592598079 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-324919029697 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) - (1 : Rat)) = N3.frac (-324919029697) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2517072936014286902500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5069533294005296518807 : Int) * (-324919029697 : Int) * (2767550961107984085759652003840000 : Int) = (-1647187838904837171669542352011479 : Int) * 2517072936014286902500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1647187838904837171669542352011479) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006829174405714761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (149113737128662935655153664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (189242895510000000 : Int) * (812397376705 : Int) * (149113737128662935655153664 : Int) = (41417142206999575187109375 : Int) * 1006829174405714761 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.hi) = N3.frac (41417142206999575187109375) (149113737128662935655153664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (149113737128662935655153664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2767550961107984085759652003840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1647187838904837171669542352011479 : Int) * 149113737128662935655153664 + (41417142206999575187109375 : Int) * 2767550961107984085759652003840000) * (2767550961107984085759652003840000 : Int) = (-878485679542925056196792352011479 : Int) * 2767550961107984085759652003840000 * 149113737128662935655153664 := rfl
  have hBridge77 : ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.hi)) = N3.frac (-878485679542925056196792352011479) (2767550961107984085759652003840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1383775480553992042879826001920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-349010816088 : Int) * 1383775480553992042879826001920000 ≤ (-439242839774470401984173824265143 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1332428817794340933243107941548032 rfl
  have hInt80 : (-439242839774470401984173824265143 : Int) * 1099511627776 < ((-349010816088 : Int)+1) * 1383775480553992042879826001920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51346662759651109636718060371967 rfl
  have hBridge81 : (rdn ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.lo))) = N3.frac (-349010816088) 1099511627776 := root129_rdn_cert (-349010816088 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2767550961107984085759652003840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-349010816084 : Int)-1) * 2767550961107984085759652003840000 < (-878485679542925056196792352011479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 976589376857338275795090639159295 rfl
  have hInt84 : (-878485679542925056196792352011479 : Int) * 1099511627776 ≤ (-349010816084 : Int) * 2767550961107984085759652003840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1790961584250645809964561364680704 rfl
  have hBridge85 : (rup ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.hi))) = N3.frac (-349010816084) 1099511627776 := root129_rup_cert (-349010816084 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G027082P01.g.lo = N3.frac (-43626352011) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-349010816088 : Int) * 137438953472 = (-43626352011 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.lo))) = q11EdgeS002G027082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G027082P01.g.hi = N3.frac (-87252704021) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-349010816084 : Int) * 274877906944 = (-87252704021 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G027082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G027082Y * q11EdgeS002G027082P01AtanValue.hi))) = q11EdgeS002G027082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G027082P01.l.lo = N3.frac (387296299039) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (387296299039 : Int) * 549755813888 = (387296299039 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.lo) = q11EdgeS002G027082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G027082P01.l.hi = N3.frac (774592598079) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (774592598079 : Int) * 1099511627776 = (774592598079 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G027082P01LogValue.hi) = q11EdgeS002G027082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G027082P01.a.lo = N3.frac (12693709011) (8589934592) := rfl
  have hInt107 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12693709011 : Int) * 8589934592 = (12693709011 : Int) * 8589934592 := rfl
  have hBridge110 : q11EdgeS002G027082P01AtanValue.lo = q11EdgeS002G027082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G027082P01.a.hi = N3.frac (812397376705) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (812397376705 : Int) * 549755813888 = (812397376705 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G027082P01AtanValue.hi = q11EdgeS002G027082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G027082P01_exact : edge (q11EdgeS002G027082X - pinnedEdge 1) q11EdgeS002G027082Y = q11EdgeS002G027082P01 := by
  rw [q11EdgeS002G027082P01U_exact]
  exact q11EdgeS002G027082P01AtU_exact

end Li2Lean.P0.Q11Data
end
