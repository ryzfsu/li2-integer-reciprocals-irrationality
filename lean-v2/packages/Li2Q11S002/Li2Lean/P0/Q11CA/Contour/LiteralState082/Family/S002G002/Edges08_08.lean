/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G002.Coordinates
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
def q11EdgeS002G002082P08U : Rat := ((230155736376710269919 : Rat) / 200802930740815405000)
def q11EdgeS002G002082P08LogArgument : Rat := ((53813792806687768077942838230445836266561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082P08AtanArgument : Rat := ((230155736376710269919 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082P08U_exact : q11EdgeS002G002082X - pinnedEdge 8 = q11EdgeS002G002082P08U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (40 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (230155736376710269919 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 8) = N3.frac (230155736376710269919) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P08U = N3.frac (230155736376710269919) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230155736376710269919 : Int) * 200802930740815405000 = (230155736376710269919 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 8) = q11EdgeS002G002082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P08LogArgument_exact : q11EdgeS002G002082P08U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P08LogArgument := by
  have hBridge1 : q11EdgeS002G002082P08U = N3.frac (230155736376710269919) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230155736376710269919 : Int) * (230155736376710269919 : Int) * (40321816994100708375080764285314025000000 : Int) = (52971662987105755005842838230445836266561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082P08U * q11EdgeS002G002082P08U) = N3.frac (52971662987105755005842838230445836266561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08U ^ 2) = (q11EdgeS002G002082P08U * q11EdgeS002G002082P08U) := pow_two q11EdgeS002G002082P08U
  have hBridge8 : (q11EdgeS002G002082P08U ^ 2) = N3.frac (52971662987105755005842838230445836266561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt10 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5803894622000000 : Int) * (5803894622000000 : Int) * (1612872679764028335003230571412561 : Int) = (33685192783280522884000000000000 : Int) * 40160586148163081 * 40160586148163081 := rfl
  have hBridge14 : (q11EdgeS002G002082Y * q11EdgeS002G002082Y) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G002082Y ^ 2) = (q11EdgeS002G002082Y * q11EdgeS002G002082Y) := pow_two q11EdgeS002G002082Y
  have hBridge16 : (q11EdgeS002G002082Y ^ 2) = N3.frac (33685192783280522884000000000000) (1612872679764028335003230571412561) := hBridge15.trans hBridge14
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1612872679764028335003230571412561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((52971662987105755005842838230445836266561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P08U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P08LogArgument = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 = (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P08U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P08AtanArgument_exact : q11EdgeS002G002082P08U / q11EdgeS002G002082Y = q11EdgeS002G002082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P08U = N3.frac (230155736376710269919) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230155736376710269919 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (230155736376710269919 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P08U / q11EdgeS002G002082Y) = N3.frac (230155736376710269919) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P08AtanArgument = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230155736376710269919 : Int) * 29019473110000000000 = (230155736376710269919 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P08U / q11EdgeS002G002082Y) = q11EdgeS002G002082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P08LogK : Int := 1
def q11EdgeS002G002082P08LogDown : Rat := ((183427035711 : Rat) / 274877906944)
def q11EdgeS002G002082P08LogUp : Rat := ((733708142845 : Rat) / 1099511627776)
def q11EdgeS002G002082P08LogY : Rat := ((-91450871233 : Rat) / 458304942655)
theorem q11EdgeS002G002082P08LogK_exact : logRed q11EdgeS002G002082P08LogArgument = q11EdgeS002G002082P08LogK := by
  have hBridge1 : q11EdgeS002G002082P08LogArgument = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2180861909965476239430767122985533088959 : Int) * 53813792806687768077942838230445836266561 + (2910594306304448948335797971697826659138 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P08LogArgument.num = (53813792806687768077942838230445836266561 : Int) ∧ q11EdgeS002G002082P08LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (-2180861909965476239430767122985533088959) (2910594306304448948335797971697826659138) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53813792806687768077942838230445836266561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53813792806687768077942838230445836266561 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53813792806687768077942838230445836266561 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53813792806687768077942838230445836266561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P08LogArgument / pow2z (1 : Int)) = N3.frac (53813792806687768077942838230445836266561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80643633988201416750161528570628050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80643633988201416750161528570628049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53813792806687768077942838230445836266561 : Int) * 3 ≤ (4 : Int) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 161133157532742362766817599591174691200317 rfl
  have hBridge42 : (q11EdgeS002G002082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80643633988201416750161528570628050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80643633988201416750161528570628049999999 rfl
  have hInt45 : (2 : Int) * 80643633988201416750161528570628050000000 ≤ (53813792806687768077942838230445836266561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154110443660470733505457550081408799683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53813792806687768077942838230445836266561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G002082P08LogDown_exact : rdn (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK) = q11EdgeS002G002082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogArgument = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53813792806687768077942838230445836266561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK) = N3.frac (53813792806687768077942838230445836266561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80643633988201416750161528570628050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733708142844 : Int) * 80643633988201416750161528570628050000000 ≤ (53813792806687768077942838230445836266561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7129086796611839667192383454885547598336 rfl
  have hInt18 : (53813792806687768077942838230445836266561 : Int) * 1099511627776 < ((733708142844 : Int)+1) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73514547191589577082969145115742502401663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK)) = N3.frac (733708142844) 1099511627776 := root129_rdn_cert (733708142844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P08LogDown = N3.frac (183427035711) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733708142844 : Int) * 274877906944 = (183427035711 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK)) = q11EdgeS002G002082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P08LogUp_exact : rup (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK) = q11EdgeS002G002082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G002082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogArgument = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80643633988201416750161528570628050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53813792806687768077942838230445836266561 : Int) * 1 * (80643633988201416750161528570628050000000 : Int) = (53813792806687768077942838230445836266561 : Int) * 40321816994100708375080764285314025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK) = N3.frac (53813792806687768077942838230445836266561) (80643633988201416750161528570628050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80643633988201416750161528570628050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733708142845 : Int)-1) * 80643633988201416750161528570628050000000 < (53813792806687768077942838230445836266561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7129086796611839667192383454885547598335 rfl
  have hInt18 : (53813792806687768077942838230445836266561 : Int) * 1099511627776 ≤ (733708142845 : Int) * 80643633988201416750161528570628050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73514547191589577082969145115742502401664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK)) = N3.frac (733708142845) 1099511627776 := root129_rup_cert (733708142845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P08LogUp = N3.frac (733708142845) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733708142845 : Int) * 1099511627776 = (733708142845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P08LogArgument / pow2z q11EdgeS002G002082P08LogK)) = q11EdgeS002G002082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P08LogY_exact : logCoordinate q11EdgeS002G002082P08LogDown = q11EdgeS002G002082P08LogY := by
  have hBridge1 : q11EdgeS002G002082P08LogDown = N3.frac (183427035711) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183427035711 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91450871233 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P08LogDown - (1 : Rat)) = N3.frac (-91450871233) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183427035711 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458304942655 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P08LogDown + (1 : Rat)) = N3.frac (458304942655) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91450871233 : Int) * 274877906944 * (458304942655 : Int) = (-91450871233 : Int) * 274877906944 * (458304942655 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P08LogDown - (1 : Rat)) / (q11EdgeS002G002082P08LogDown + (1 : Rat))) = N3.frac (-91450871233) (458304942655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P08LogDown = ((q11EdgeS002G002082P08LogDown - (1 : Rat)) / (q11EdgeS002G002082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P08LogDown = N3.frac (-91450871233) (458304942655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt23 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91450871233 : Int) * 458304942655 = (-91450871233 : Int) * 458304942655 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P08LogDown = q11EdgeS002G002082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P08LogH0 : Rat := ((41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316 : Rat) / 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875)
def q11EdgeS002G002082P08LogH1 : Rat := ((65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569 : Rat) / 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875)
def q11EdgeS002G002082P08LogH2 : Rat := ((188866757868485490015167943481698802314843545072257134303150204479172896 : Rat) / 917407825781717719322212999812358283753198646579565676999116525522171875)
def q11EdgeS002G002082P08LogH3 : Rat := ((643910570922629220615307797606166400553597955289 : Rat) / 4367705609458393556164275570529633393884821611875)
def q11EdgeS002G002082P08LogH4 : Rat := ((2385746981725503945401876 : Rat) / 20794298625738281006453475)
def q11EdgeS002G002082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P08LogP1 : Rat := ((8363261849274746940289 : Rat) / 210043420462002838449025)
def q11EdgeS002G002082P08LogP2 : Rat := ((69944148759534460008772435349920167331403521 : Rat) / 44118238479377712688528036065955892867523450625)
def q11EdgeS002G002082P08LogP3 : Rat := ((584961230900612165254983461588274359349696835838288340658751357569 : Rat) / 9266745714966845649719323230427861452052511581611774515142591166890625)
def q11EdgeS002G002082P08LogP4 : Rat := ((4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441 : Rat) / 1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625)
def q11EdgeS002G002082P08LogP5 : Rat := ((40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449 : Rat) / 408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625)
def q11EdgeS002G002082P08LogP6 : Rat := ((342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761 : Rat) / 85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625)
theorem q11EdgeS002G002082P08LogH6_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 6 0 = q11EdgeS002G002082P08LogH6 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P08LogH5_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 5 1 = q11EdgeS002G002082P08LogH5 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210043420462002838449025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH6)) = q11EdgeS002G002082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 5 0 q11EdgeS002G002082P08LogH6 q11EdgeS002G002082P08LogH5 q11EdgeS002G002082P08LogH6_exact hBridge32
theorem q11EdgeS002G002082P08LogH4_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 4 2 = q11EdgeS002G002082P08LogH4 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH4 = N3.frac (2385746981725503945401876) (20794298625738281006453475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2310477625082031222939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (1 : Int) * (2310477625082031222939275 : Int) = (8363261849274746940289 : Int) * 210043420462002838449025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH5) = N3.frac (8363261849274746940289) (2310477625082031222939275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2310477625082031222939275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20794298625738281006453475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2310477625082031222939275 + (8363261849274746940289 : Int) * 9) * (20794298625738281006453475 : Int) = (2385746981725503945401876 : Int) * 9 * 2310477625082031222939275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH5)) = N3.frac (2385746981725503945401876) (20794298625738281006453475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20794298625738281006453475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20794298625738281006453475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2385746981725503945401876 : Int) * 20794298625738281006453475 = (2385746981725503945401876 : Int) * 20794298625738281006453475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH5)) = q11EdgeS002G002082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 4 1 q11EdgeS002G002082P08LogH5 q11EdgeS002G002082P08LogH4 q11EdgeS002G002082P08LogH5_exact hBridge32
theorem q11EdgeS002G002082P08LogH3_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 3 3 = q11EdgeS002G002082P08LogH3 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH3 = N3.frac (643910570922629220615307797606166400553597955289) (4367705609458393556164275570529633393884821611875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH4 = N3.frac (2385746981725503945401876) (20794298625738281006453475) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20794298625738281006453475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (2385746981725503945401876 : Int) * (4367705609458393556164275570529633393884821611875 : Int) = (19952626714287284020411287530504487141480582164 : Int) * 210043420462002838449025 * 20794298625738281006453475 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH4) = N3.frac (19952626714287284020411287530504487141480582164) (4367705609458393556164275570529633393884821611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4367705609458393556164275570529633393884821611875 + (19952626714287284020411287530504487141480582164 : Int) * 7) * (4367705609458393556164275570529633393884821611875 : Int) = (643910570922629220615307797606166400553597955289 : Int) * 7 * 4367705609458393556164275570529633393884821611875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH4)) = N3.frac (643910570922629220615307797606166400553597955289) (4367705609458393556164275570529633393884821611875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (643910570922629220615307797606166400553597955289 : Int) * 4367705609458393556164275570529633393884821611875 = (643910570922629220615307797606166400553597955289 : Int) * 4367705609458393556164275570529633393884821611875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH4)) = q11EdgeS002G002082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 3 2 q11EdgeS002G002082P08LogH4 q11EdgeS002G002082P08LogH3 q11EdgeS002G002082P08LogH4_exact hBridge32
theorem q11EdgeS002G002082P08LogH2_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 2 4 = q11EdgeS002G002082P08LogH2 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH2 = N3.frac (188866757868485490015167943481698802314843545072257134303150204479172896) (917407825781717719322212999812358283753198646579565676999116525522171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH3 = N3.frac (643910570922629220615307797606166400553597955289) (4367705609458393556164275570529633393884821611875) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4367705609458393556164275570529633393884821611875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (643910570922629220615307797606166400553597955289 : Int) * (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) = (5385192712141946150725343519227145564203815756343998903326899374738521 : Int) * 210043420462002838449025 * 4367705609458393556164275570529633393884821611875 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH3) = N3.frac (5385192712141946150725343519227145564203815756343998903326899374738521) (917407825781717719322212999812358283753198646579565676999116525522171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 917407825781717719322212999812358283753198646579565676999116525522171875 + (5385192712141946150725343519227145564203815756343998903326899374738521 : Int) * 5) * (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) = (188866757868485490015167943481698802314843545072257134303150204479172896 : Int) * 5 * 917407825781717719322212999812358283753198646579565676999116525522171875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH3)) = N3.frac (188866757868485490015167943481698802314843545072257134303150204479172896) (917407825781717719322212999812358283753198646579565676999116525522171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (188866757868485490015167943481698802314843545072257134303150204479172896 : Int) * 917407825781717719322212999812358283753198646579565676999116525522171875 = (188866757868485490015167943481698802314843545072257134303150204479172896 : Int) * 917407825781717719322212999812358283753198646579565676999116525522171875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH3)) = q11EdgeS002G002082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 2 3 q11EdgeS002G002082P08LogH3 q11EdgeS002G002082P08LogH2 q11EdgeS002G002082P08LogH3_exact hBridge32
theorem q11EdgeS002G002082P08LogH1_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 1 5 = q11EdgeS002G002082P08LogH1 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH1 = N3.frac (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569) (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH2 = N3.frac (188866757868485490015167943481698802314843545072257134303150204479172896) (917407825781717719322212999812358283753198646579565676999116525522171875) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (917407825781717719322212999812358283753198646579565676999116525522171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (188866757868485490015167943481698802314843545072257134303150204479172896 : Int) * (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) = (1579542150677715821900594296888340075780797134510599174091949816706057459046282160001419206944 : Int) * 210043420462002838449025 * 917407825781717719322212999812358283753198646579565676999116525522171875 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH2) = N3.frac (1579542150677715821900594296888340075780797134510599174091949816706057459046282160001419206944) (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 + (1579542150677715821900594296888340075780797134510599174091949816706057459046282160001419206944 : Int) * 3) * (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) = (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569 : Int) * 3 * 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH2)) = N3.frac (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569) (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569 : Int) * 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 = (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569 : Int) * 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH2)) = q11EdgeS002G002082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 1 4 q11EdgeS002G002082P08LogH2 q11EdgeS002G002082P08LogH1 q11EdgeS002G002082P08LogH2_exact hBridge32
theorem q11EdgeS002G002082P08LogH0_exact : hsum (q11EdgeS002G002082P08LogY ^ 2) 0 6 = q11EdgeS002G002082P08LogH0 := by
  have hBridge1 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt2 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge6 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge8 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P08LogH0 = N3.frac (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316) (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P08LogH1 = N3.frac (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569) (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875) := rfl
  have hInt19 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8363261849274746940289 : Int) * (65811368045944776744413895717699251228218119292668773031194659770228358409474160842126244597569 : Int) * (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) = (550397703627229102514235750106087542273875578308566868418601131248342468626080170770066421765271217125329098877557441 : Int) * 210043420462002838449025 * 192695477685801182767539904262432733457311966474474521571308129860566902851283636046374476171875 := rfl
  have hBridge23 : ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH1) = N3.frac (550397703627229102514235750106087542273875578308566868418601131248342468626080170770066421765271217125329098877557441) (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 + (550397703627229102514235750106087542273875578308566868418601131248342468626080170770066421765271217125329098877557441 : Int) * 1) * (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) = (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316 : Int) * 1 * 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH1)) = N3.frac (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316) (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316 : Int) * 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 = (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316 : Int) * 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P08LogY ^ 2) * q11EdgeS002G002082P08LogH1)) = q11EdgeS002G002082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 0 5 q11EdgeS002G002082P08LogH1 q11EdgeS002G002082P08LogH0 q11EdgeS002G002082P08LogH1_exact hBridge32
theorem q11EdgeS002G002082P08LogP0_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P08LogP0 := by
  have hBridge1 : q11EdgeS002G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P08LogP1_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P08LogP1 := by
  have hBridge1 : q11EdgeS002G002082P08LogP1 = N3.frac (8363261849274746940289) (210043420462002838449025) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8363261849274746940289 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 1 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP0 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8363261849274746940289 : Int) * 210043420462002838449025 = (8363261849274746940289 : Int) * 210043420462002838449025 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP0 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 0 q11EdgeS002G002082P08LogP0 q11EdgeS002G002082P08LogP1 q11EdgeS002G002082P08LogP0_exact hBridge19
theorem q11EdgeS002G002082P08LogP2_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P08LogP2 := by
  have hBridge1 : q11EdgeS002G002082P08LogP2 = N3.frac (69944148759534460008772435349920167331403521) (44118238479377712688528036065955892867523450625) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP1 = N3.frac (8363261849274746940289) (210043420462002838449025) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44118238479377712688528036065955892867523450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8363261849274746940289 : Int) * (8363261849274746940289 : Int) * (44118238479377712688528036065955892867523450625 : Int) = (69944148759534460008772435349920167331403521 : Int) * 210043420462002838449025 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP1 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (69944148759534460008772435349920167331403521) (44118238479377712688528036065955892867523450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44118238479377712688528036065955892867523450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44118238479377712688528036065955892867523450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69944148759534460008772435349920167331403521 : Int) * 44118238479377712688528036065955892867523450625 = (69944148759534460008772435349920167331403521 : Int) * 44118238479377712688528036065955892867523450625 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP1 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 1 q11EdgeS002G002082P08LogP1 q11EdgeS002G002082P08LogP2 q11EdgeS002G002082P08LogP1_exact hBridge19
theorem q11EdgeS002G002082P08LogP3_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P08LogP3 := by
  have hBridge1 : q11EdgeS002G002082P08LogP3 = N3.frac (584961230900612165254983461588274359349696835838288340658751357569) (9266745714966845649719323230427861452052511581611774515142591166890625) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP2 = N3.frac (69944148759534460008772435349920167331403521) (44118238479377712688528036065955892867523450625) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (44118238479377712688528036065955892867523450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9266745714966845649719323230427861452052511581611774515142591166890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69944148759534460008772435349920167331403521 : Int) * (8363261849274746940289 : Int) * (9266745714966845649719323230427861452052511581611774515142591166890625 : Int) = (584961230900612165254983461588274359349696835838288340658751357569 : Int) * 44118238479377712688528036065955892867523450625 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP2 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (584961230900612165254983461588274359349696835838288340658751357569) (9266745714966845649719323230427861452052511581611774515142591166890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9266745714966845649719323230427861452052511581611774515142591166890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9266745714966845649719323230427861452052511581611774515142591166890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (584961230900612165254983461588274359349696835838288340658751357569 : Int) * 9266745714966845649719323230427861452052511581611774515142591166890625 = (584961230900612165254983461588274359349696835838288340658751357569 : Int) * 9266745714966845649719323230427861452052511581611774515142591166890625 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP2 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 2 q11EdgeS002G002082P08LogP2 q11EdgeS002G002082P08LogP3 q11EdgeS002G002082P08LogP2_exact hBridge19
theorem q11EdgeS002G002082P08LogP4_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P08LogP4 := by
  have hBridge1 : q11EdgeS002G002082P08LogP4 = N3.frac (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441) (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP3 = N3.frac (584961230900612165254983461588274359349696835838288340658751357569) (9266745714966845649719323230427861452052511581611774515142591166890625) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (9266745714966845649719323230427861452052511581611774515142591166890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (584961230900612165254983461588274359349696835838288340658751357569 : Int) * (8363261849274746940289 : Int) * (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 : Int) = (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441 : Int) * 9266745714966845649719323230427861452052511581611774515142591166890625 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP3 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441) (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441 : Int) * 1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 = (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441 : Int) * 1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP3 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 3 q11EdgeS002G002082P08LogP3 q11EdgeS002G002082P08LogP4 q11EdgeS002G002082P08LogP3_exact hBridge19
theorem q11EdgeS002G002082P08LogP5_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P08LogP5 := by
  have hBridge1 : q11EdgeS002G002082P08LogP5 = N3.frac (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449) (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP4 = N3.frac (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441) (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4892183945695885940799916973688029836874912137393173698319165198724709935244307731197441 : Int) * (8363261849274746940289 : Int) * (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 : Int) = (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449 : Int) * 1946418966523244270379190952145785186437494610853277995669779089500675786376602384306812890625 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP4 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449) (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449 : Int) * 408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 = (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449 : Int) * 408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP4 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 4 q11EdgeS002G002082P08LogP4 q11EdgeS002G002082P08LogP5 q11EdgeS002G002082P08LogP4_exact hBridge19
theorem q11EdgeS002G002082P08LogP6_exact : (q11EdgeS002G002082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P08LogP6 := by
  have hBridge1 : q11EdgeS002G002082P08LogP6 = N3.frac (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761) (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625) := rfl
  have hBridge2 : q11EdgeS002G002082P08LogP5 = N3.frac (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449) (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625) := rfl
  have hBridge3 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hInt4 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge8 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge10 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge9.trans hBridge8
  have hInt11 : (408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40914615352672803215358330161542546140375668781593297799557393390231171035538324042266718274578853384896600449 : Int) * (8363261849274746940289 : Int) * (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 : Int) = (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761 : Int) * 408832497380658823390606586747282373686960147454934441585241643843990836669721744666870292172029041317100251962890625 * 210043420462002838449025 := rfl
  have hBridge15 : (q11EdgeS002G002082P08LogP5 * (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761) (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761 : Int) * 85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 = (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761 : Int) * 85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 := rfl
  have hBridge19 : (q11EdgeS002G002082P08LogP5 * (q11EdgeS002G002082P08LogY ^ 2)) = q11EdgeS002G002082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08LogY ^ 2) 5 q11EdgeS002G002082P08LogP5 q11EdgeS002G002082P08LogP6 q11EdgeS002G002082P08LogP5_exact hBridge19
def q11EdgeS002G002082P08LogPositive : QI := ⟨((79339966743 : Rat) / 274877906944), ((39669983827 : Rat) / 137438953472)⟩
theorem q11EdgeS002G002082P08LogPositive_exact : logPos q11EdgeS002G002082P08LogArgument q11EdgeS002G002082P08LogK = q11EdgeS002G002082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P08LogArgument q11EdgeS002G002082P08LogK q11EdgeS002G002082P08LogDown q11EdgeS002G002082P08LogUp q11EdgeS002G002082P08LogY q11EdgeS002G002082P08LogH0 q11EdgeS002G002082P08LogP6 q11EdgeS002G002082P08LogPositive
    q11EdgeS002G002082P08LogDown_exact q11EdgeS002G002082P08LogUp_exact q11EdgeS002G002082P08LogY_exact q11EdgeS002G002082P08LogH0_exact q11EdgeS002G002082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08LogDown = N3.frac (183427035711) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G002082P08LogUp = N3.frac (733708142845) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G002082P08LogY = N3.frac (-91450871233) (458304942655) := rfl
  have hBridge7 : q11EdgeS002G002082P08LogH0 = N3.frac (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316) (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875) := rfl
  have hBridge8 : q11EdgeS002G002082P08LogP6 = N3.frac (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761) (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183427035711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183427035710 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458304942655 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458304942654 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91450871233 : Int) * 1 < (0 : Int) * 458304942655 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91450871232 rfl
  have hBridge16 : q11EdgeS002G002082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P08LogY) = N3.frac (91450871233) (458304942655) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91450871233) (458304942655))
  have hInt18 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91450871233 : Int) * (41024814944312452618184287838087042537282930176347076585357523871803435298928532892790225346796146307518254043203729316 : Int) * (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) = (-3751755068829972170103985021344706080122854849246046483123520248868019561009360124448163892270907145069480270302005868462903166628 : Int) * 458304942655 * 40474417240685223515670052087980954995009054598038509716938922740555092830302452722020158925030875090392924944326171875 := rfl
  have hBridge22 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0) = N3.frac (-3751755068829972170103985021344706080122854849246046483123520248868019561009360124448163892270907145069480270302005868462903166628) (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3751755068829972170103985021344706080122854849246046483123520248868019561009360124448163892270907145069480270302005868462903166628 : Int) * (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) = (-7503510137659944340207970042689412160245709698492092966247040497736039122018720248896327784541814290138960540604011736925806333256 : Int) * 1 * 18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) = N3.frac (-7503510137659944340207970042689412160245709698492092966247040497736039122018720248896327784541814290138960540604011736925806333256) (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39355826086163836190508048164899828568212588044075479481255669733104788665618936714977135526024760205902252895821009255189736116940479686612659912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91450871233 : Int) * (342179641656759300692139050845939085470758106897522362203898852399222712264525815464496302640828218214067952682480242019000493589761 : Int) * (39355826086163836190508048164899828568212588044075479481255669733104788665618936714977135526024760205902252895821009255189736116940479686612659912109375 : Int) = (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 458304942655 * 85872576145856395358206958207477219266631886820089305548219845726692577787291890612650097006239454137973075654612174575718980071230712890625 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) = N3.frac (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313) (39355826086163836190508048164899828568212588044075479481255669733104788665618936714977135526024760205902252895821009255189736116940479686612659912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458304942655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91450871233 : Int) * (-91450871233 : Int) * (210043420462002838449025 : Int) = (8363261849274746940289 : Int) * 458304942655 * 458304942655 := rfl
  have hBridge37 : (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) = N3.frac (8363261849274746940289) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P08LogY ^ 2) = (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogY) := pow_two q11EdgeS002G002082P08LogY
  have hBridge39 : (q11EdgeS002G002082P08LogY ^ 2) = N3.frac (8363261849274746940289) (210043420462002838449025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210043420462002838449025 - (8363261849274746940289 : Int) * 1) * (210043420462002838449025 : Int) = (201680158612728091508736 : Int) * 1 * 210043420462002838449025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2)) = N3.frac (201680158612728091508736) (210043420462002838449025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39355826086163836190508048164899828568212588044075479481255669733104788665618936714977135526024760205902252895821009255189736116940479686612659912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210043420462002838449025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37788802095937737418296540003517960090266215764394406253702451282101352037355852194805581266024589408527768414487174963193940319405142651699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201680158612728091508736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 210043420462002838449025 * (37788802095937737418296540003517960090266215764394406253702451282101352037355852194805581266024589408527768414487174963193940319405142651699200000000000 : Int) = (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 39355826086163836190508048164899828568212588044075479481255669733104788665618936714977135526024760205902252895821009255189736116940479686612659912109375 * (201680158612728091508736 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))) = N3.frac (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313) (37788802095937737418296540003517960090266215764394406253702451282101352037355852194805581266024589408527768414487174963193940319405142651699200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37788802095937737418296540003517960090266215764394406253702451282101352037355852194805581266024589408527768414487174963193940319405142651699200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * (18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 : Int) = (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 1 * 37788802095937737418296540003517960090266215764394406253702451282101352037355852194805581266024589408527768414487174963193940319405142651699200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2)))) = N3.frac (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313) (18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G002082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G002082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733708142845 : Int) * 274877906944 - (183427035711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733708142844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183427035711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (733708142844 : Int) = (1 : Int) * 1099511627776 * (183427035711 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) / q11EdgeS002G002082P08LogDown) = N3.frac (1) (733708142844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-7503510137659944340207970042689412160245709698492092966247040497736039122018720248896327784541814290138960540604011736925806333256 : Int) * 18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 - (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125) * (124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000 : Int) = (-50443637363713692930501418345145473704262243084270608431635995559166916881932884717618218425222961893571489442119598694984733938490073607573312747463213 : Int) * 18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 * 18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) = N3.frac (-50443637363713692930501418345145473704262243084270608431635995559166916881932884717618218425222961893571489442119598694984733938490073607573312747463213) (124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-50443637363713692930501418345145473704262243084270608431635995559166916881932884717618218425222961893571489442119598694984733938490073607573312747463213 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000) * (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Int) = (1757516016296796354775086667490310980520796363763817546182729769272947087250867085822546243810123065764437731462663733552033494779381529773316341879287301556519 : Int) * 124703046916594533480378582011609268297878512022501540637218089230934461723274312242858418177881145048141635767807677378540003054036970750607360000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogK : Rat) * L2.lo)) = N3.frac (1757516016296796354775086667490310980520796363763817546182729769272947087250867085822546243810123065764437731462663733552033494779381529773316341879287301556519) (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-7503510137659944340207970042689412160245709698492092966247040497736039122018720248896327784541814290138960540604011736925806333256 : Int) * 18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 + (31292626347706377591671936114242815026348080820776166672646740041317789368592160183847971456010979232367553569877437547946290078640675138245313 : Int) * 18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125) * (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) = (-252218184753255125703886170675379584981285423682379707986952977401149741682690325261008519992148693371132817874339457863012791527995222847582004613125407 : Int) * 18549625472486784696255020716082974593719760578759803271303353268747577262459967241071297591890261652406997408027125268787548828125 * 18894401047968868709148270001758980045133107882197203126851225641050676018677926097402790633012294704263884207243587481596970159702571325849600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) = N3.frac (-252218184753255125703886170675379584981285423682379707986952977401149741682690325261008519992148693371132817874339457863012791527995222847582004613125407) (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733708142844 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-252218184753255125703886170675379584981285423682379707986952977401149741682690325261008519992148693371132817874339457863012791527995222847582004613125407 : Int) * 733708142844 + (1 : Int) * 623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000) * (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) = (-252218184752405311999807458269378426499670715659953838561089261270060230028456666133312533135512612612077327435747767478489769971618287041834804613125407 : Int) * 623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 * 733708142844 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) / q11EdgeS002G002082P08LogDown)) = N3.frac (-252218184752405311999807458269378426499670715659953838561089261270060230028456666133312533135512612612077327435747767478489769971618287041834804613125407) (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-252218184752405311999807458269378426499670715659953838561089261270060230028456666133312533135512612612077327435747767478489769971618287041834804613125407 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000) * (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Int) = (1757516036474170892405195541425192959905975979696017252614176147064810974793775756730097330716554397961648784839027324584012087549607304997188013163084595050201 : Int) * 623515234582972667401892910058046341489392560112507703186090446154672308616371561214292090889405725240708178839038386892700015270184853753036800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) / q11EdgeS002G002082P08LogDown)) + ((q11EdgeS002G002082P08LogK : Rat) * L2.hi)) = N3.frac (1757516036474170892405195541425192959905975979696017252614176147064810974793775756730097330716554397961648784839027324584012087549607304997188013163084595050201) (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317359866972 : Int) * 6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 ≤ (1757516016296796354775086667490310980520796363763817546182729769272947087250867085822546243810123065764437731462663733552033494779381529773316341879287301556519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299671317106556391681191068007016009042887015410016170332006831186265928570750402805182101181733407288906743312178575218250357191713753572899833174784154271744 rfl
  have hInt115 : (1757516016296796354775086667490310980520796363763817546182729769272947087250867085822546243810123065764437731462663733552033494779381529773316341879287301556519 : Int) * 1099511627776 < ((317359866972 : Int)+1) * 6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5789344645617786063415419381778592794564462204438691868594657682042955835261003124678139098910119378264884065662805671780773229431185208859100166825215845728255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogK : Rat) * L2.lo))) = N3.frac (317359866972) 1099511627776 := root129_rdn_cert (317359866972 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317359870616 : Int)-1) * 6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 < (1757516036474170892405195541425192959905975979696017252614176147064810974793775756730097330716554397961648784839027324584012087549607304997188013163084595050201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3272441228023365842973785879281859671217081977315573360484504658466302084758840555434404433885759580094142386636104964552091553401425719978457656836293945982975 rfl
  have hInt119 : (1757516036474170892405195541425192959905975979696017252614176147064810974793775756730097330716554397961648784839027324584012087549607304997188013163084595050201 : Int) * 1099511627776 ≤ (317359870616 : Int) * 6089015962724342455096610449785608803607349219848708038926664513229221763831753527483321200091852785553790808974984246999023586622898962432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2816574734700976612122824570503749132390267242533134678442159854762919679072912972048916766206093205459648422338879282446932033221473242453542343163706054017024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) / q11EdgeS002G002082P08LogDown)) + ((q11EdgeS002G002082P08LogK : Rat) * L2.hi))) = N3.frac (317359870616) 1099511627776 := root129_rup_cert (317359870616 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P08LogPositive.lo = N3.frac (79339966743) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G002082P08LogPositive.hi = N3.frac (39669983827) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317359866972 : Int) * 274877906944 = (79339966743 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogK : Rat) * L2.lo))) = q11EdgeS002G002082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317359870616 : Int) * 137438953472 = (39669983827 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P08LogY * q11EdgeS002G002082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P08LogY) * q11EdgeS002G002082P08LogP6) / ((1 : Rat) - (q11EdgeS002G002082P08LogY ^ 2))))) + ((q11EdgeS002G002082P08LogUp - q11EdgeS002G002082P08LogDown) / q11EdgeS002G002082P08LogDown)) + ((q11EdgeS002G002082P08LogK : Rat) * L2.hi))) = q11EdgeS002G002082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P08LogValue : QI := ⟨((79339966743 : Rat) / 274877906944), ((39669983827 : Rat) / 137438953472)⟩
theorem q11EdgeS002G002082P08LogValue_exact : logI q11EdgeS002G002082P08LogArgument = q11EdgeS002G002082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P08LogArgument q11EdgeS002G002082P08LogK q11EdgeS002G002082P08LogPositive q11EdgeS002G002082P08LogValue q11EdgeS002G002082P08LogK_exact q11EdgeS002G002082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08LogArgument = N3.frac (53813792806687768077942838230445836266561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (53813792806687768077942838230445836266561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53813792806687768077942838230445836266560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P08LogPositive.lo = N3.frac (79339966743) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G002082P08LogPositive.hi = N3.frac (39669983827) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G002082P08LogValue.lo = N3.frac (79339966743) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G002082P08LogValue.hi = N3.frac (39669983827) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79339966743 : Int) * 274877906944 = (79339966743 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G002082P08LogPositive.lo = q11EdgeS002G002082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39669983827 : Int) * 137438953472 = (39669983827 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G002082P08LogPositive.hi = q11EdgeS002G002082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P08AtanMagnitude : Rat := ((230155736376710269919 : Rat) / 29019473110000000000)
def q11EdgeS002G002082P08AtanReduced : Rat := ((29019473110000000000 : Rat) / 230155736376710269919)
def q11EdgeS002G002082P08AtanRatio : Rat := ((-114077843936710269919 : Rat) / 949642418616841079676)
def q11EdgeS002G002082P08AtanDown : Rat := ((-132081205959 : Rat) / 1099511627776)
def q11EdgeS002G002082P08AtanUp : Rat := ((-66040602979 : Rat) / 549755813888)
def q11EdgeS002G002082P08AtanIndex : Nat := 1
theorem q11EdgeS002G002082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P08AtanArgument = q11EdgeS002G002082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P08AtanArgument = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (230155736376710269919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230155736376710269919 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P08AtanMagnitude = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230155736376710269919 : Int) * 29019473110000000000 = (230155736376710269919 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P08AtanArgument = q11EdgeS002G002082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P08AtanMagnitude = q11EdgeS002G002082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P08AtanMagnitude = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (230155736376710269919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201136263266710269918 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (230155736376710269919 : Int) = (29019473110000000000 : Int) * 1 * (230155736376710269919 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P08AtanMagnitude) = N3.frac (29019473110000000000) (230155736376710269919) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P08AtanReduced = N3.frac (29019473110000000000) (230155736376710269919) := rfl
  have hInt14 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 230155736376710269919 = (29019473110000000000 : Int) * 230155736376710269919 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P08AtanMagnitude) = q11EdgeS002G002082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P08AtanIndex_exact : atIdx q11EdgeS002G002082P08AtanReduced = q11EdgeS002G002082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P08AtanReduced = N3.frac (29019473110000000000) (230155736376710269919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (230155736376710269919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230155736376710269918 rfl
  have hInt12 : (1 : Int) * 230155736376710269919 ≤ (29019473110000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2000048503289730081 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G002082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (230155736376710269919 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230155736376710269918 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (29019473110000000000 : Int) * 8 < (3 : Int) * 230155736376710269919 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458311424250130809756 rfl
  have hBridge25 : q11EdgeS002G002082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G002082P08AtanIndex]
theorem q11EdgeS002G002082P08AtanRatio_exact : (q11EdgeS002G002082P08AtanReduced - (q11EdgeS002G002082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P08AtanReduced * ((q11EdgeS002G002082P08AtanIndex : Rat) / 4)) = q11EdgeS002G002082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P08AtanReduced = N3.frac (29019473110000000000) (230155736376710269919) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G002082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G002082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G002082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (920622945506841079676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 4 - (1 : Int) * 230155736376710269919) * (920622945506841079676 : Int) = (-114077843936710269919 : Int) * 230155736376710269919 * 4 := rfl
  have hBridge16 : (q11EdgeS002G002082P08AtanReduced - ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-114077843936710269919) (920622945506841079676) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (1 : Int) * (230155736376710269919 : Int) = (7254868277500000000 : Int) * 230155736376710269919 * 4 := rfl
  have hBridge22 : (q11EdgeS002G002082P08AtanReduced * ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (7254868277500000000) (230155736376710269919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 230155736376710269919 + (7254868277500000000 : Int) * 1) * (230155736376710269919 : Int) = (237410604654210269919 : Int) * 1 * 230155736376710269919 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P08AtanReduced * ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (237410604654210269919) (230155736376710269919) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (920622945506841079676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (230155736376710269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (949642418616841079676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (237410604654210269919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-114077843936710269919 : Int) * 230155736376710269919 * (949642418616841079676 : Int) = (-114077843936710269919 : Int) * 920622945506841079676 * (237410604654210269919 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P08AtanReduced - ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P08AtanReduced * ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-114077843936710269919) (949642418616841079676) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P08AtanRatio = N3.frac (-114077843936710269919) (949642418616841079676) := rfl
  have hInt35 : (949642418616841079676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (949642418616841079676 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-114077843936710269919 : Int) * 949642418616841079676 = (-114077843936710269919 : Int) * 949642418616841079676 := rfl
  have hBridge38 : ((q11EdgeS002G002082P08AtanReduced - ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P08AtanReduced * ((q11EdgeS002G002082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P08AtanDown_exact : rdn q11EdgeS002G002082P08AtanRatio = q11EdgeS002G002082P08AtanDown := by
  have hBridge1 : q11EdgeS002G002082P08AtanRatio = N3.frac (-114077843936710269919) (949642418616841079676) := rfl
  have hInt2 : 0 < (949642418616841079676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-132081205959 : Int) * 949642418616841079676 ≤ (-114077843936710269919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 705081749521667319140 rfl
  have hInt4 : (-114077843936710269919 : Int) * 1099511627776 < ((-132081205959 : Int)+1) * 949642418616841079676 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244560669095173760535 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P08AtanRatio) = N3.frac (-132081205959) 1099511627776 := root129_rdn_cert (-132081205959 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132081205959 : Int) * 1099511627776 = (-132081205959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P08AtanRatio) = q11EdgeS002G002082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P08AtanUp_exact : rup q11EdgeS002G002082P08AtanRatio = q11EdgeS002G002082P08AtanUp := by
  have hBridge1 : q11EdgeS002G002082P08AtanRatio = N3.frac (-114077843936710269919) (949642418616841079676) := rfl
  have hInt2 : 0 < (949642418616841079676 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-132081205958 : Int)-1) * 949642418616841079676 < (-114077843936710269919 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705081749521667319139 rfl
  have hInt4 : (-114077843936710269919 : Int) * 1099511627776 ≤ (-132081205958 : Int) * 949642418616841079676 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244560669095173760536 rfl
  have hBridge5 : (rup q11EdgeS002G002082P08AtanRatio) = N3.frac (-132081205958) 1099511627776 := root129_rup_cert (-132081205958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P08AtanUp = N3.frac (-66040602979) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-132081205958 : Int) * 549755813888 = (-66040602979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P08AtanRatio) = q11EdgeS002G002082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P08AtanH0 : Rat := ((989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G002082P08AtanH1 : Rat := ((815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G002082P08AtanH2 : Rat := ((134660467282915655742263091144439864905261926120056612230460854996521263277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G002082P08AtanH3 : Rat := ((15898209619722938206512686627923557084513284656295 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G002082P08AtanH4 : Rat := ((13141175011052666927780807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P08AtanP1 : Rat := ((17445444967583777109681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082P08AtanP2 : Rat := ((304343550116994133969209212564841502303921761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082P08AtanP3 : Rat := ((5309408654805096373659017995237524001880971910814084235067739668241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082P08AtanP4 : Rat := ((92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082P08AtanP5 : Rat := ((1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082P08AtanP6 : Rat := ((28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082P08AtanH6_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 6 0 = q11EdgeS002G002082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P08AtanH5_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 5 1 = q11EdgeS002G002082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17445444967583777109681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH6)) = q11EdgeS002G002082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 5 0 q11EdgeS002G002082P08AtanH6 q11EdgeS002G002082P08AtanH5 q11EdgeS002G002082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0db3d21cbdf97a46 : q11EdgeS002G002082P08AtanH4 = N3.frac (13141175011052666927780807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanH4_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 4 2 = q11EdgeS002G002082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH4 = N3.frac (13141175011052666927780807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db3d21cbdf97a46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17445444967583777109681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17445444967583777109681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH5) = N3.frac (-17445444967583777109681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17445444967583777109681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141175011052666927780807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH5)) = N3.frac (13141175011052666927780807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141175011052666927780807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141175011052666927780807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH5)) = q11EdgeS002G002082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 4 1 q11EdgeS002G002082P08AtanH5 q11EdgeS002G002082P08AtanH4 q11EdgeS002G002082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_306f70d3a9a3a952 : q11EdgeS002G002082P08AtanH3 = N3.frac (15898209619722938206512686627923557084513284656295) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanH3_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 3 3 = q11EdgeS002G002082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH3 = N3.frac (15898209619722938206512686627923557084513284656295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_306f70d3a9a3a952
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH4 = N3.frac (13141175011052666927780807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0db3d21cbdf97a46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17445444967583777109681 : Int) * (13141175011052666927780807 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25472627273856270532549504565079447385996188063 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH4) = N3.frac (-25472627273856270532549504565079447385996188063) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25472627273856270532549504565079447385996188063 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15898209619722938206512686627923557084513284656295 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH4)) = N3.frac (15898209619722938206512686627923557084513284656295) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15898209619722938206512686627923557084513284656295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15898209619722938206512686627923557084513284656295 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH4)) = q11EdgeS002G002082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 3 2 q11EdgeS002G002082P08AtanH4 q11EdgeS002G002082P08AtanH3 q11EdgeS002G002082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a949dcb88d0a492b : q11EdgeS002G002082P08AtanH2 = N3.frac (134660467282915655742263091144439864905261926120056612230460854996521263277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanH2_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 2 4 = q11EdgeS002G002082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH2 = N3.frac (134660467282915655742263091144439864905261926120056612230460854996521263277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a949dcb88d0a492b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH3 = N3.frac (15898209619722938206512686627923557084513284656295) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_306f70d3a9a3a952
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-17445444967583777109681 : Int) * (15898209619722938206512686627923557084513284656295 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-277351341003987527130163282552972162690866787873209508980564500602091895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH3) = N3.frac (-277351341003987527130163282552972162690866787873209508980564500602091895) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-277351341003987527130163282552972162690866787873209508980564500602091895 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134660467282915655742263091144439864905261926120056612230460854996521263277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH3)) = N3.frac (134660467282915655742263091144439864905261926120056612230460854996521263277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134660467282915655742263091144439864905261926120056612230460854996521263277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134660467282915655742263091144439864905261926120056612230460854996521263277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH3)) = q11EdgeS002G002082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 2 3 q11EdgeS002G002082P08AtanH3 q11EdgeS002G002082P08AtanH2 q11EdgeS002G002082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7d2ff5c1fefa5f0 : q11EdgeS002G002082P08AtanH1 = N3.frac (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanH1_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 1 5 = q11EdgeS002G002082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH1 = N3.frac (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7d2ff5c1fefa5f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH2 = N3.frac (134660467282915655742263091144439864905261926120056612230460854996521263277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a949dcb88d0a492b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17445444967583777109681 : Int) * (134660467282915655742263091144439864905261926120056612230460854996521263277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2349211771293220789933081657415353869271847371675975377709585574581569707540702807244505906484637 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH2) = N3.frac (-2349211771293220789933081657415353869271847371675975377709585574581569707540702807244505906484637) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2349211771293220789933081657415353869271847371675975377709585574581569707540702807244505906484637 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH2)) = N3.frac (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH2)) = q11EdgeS002G002082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 1 4 q11EdgeS002G002082P08AtanH2 q11EdgeS002G002082P08AtanH1 q11EdgeS002G002082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_93658042d98c0e64 : q11EdgeS002G002082P08AtanH0 = N3.frac (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanH0_exact : hsum (-q11EdgeS002G002082P08AtanDown ^ 2) 0 6 = q11EdgeS002G002082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge8 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (-17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P08AtanH0 = N3.frac (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93658042d98c0e64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P08AtanH1 = N3.frac (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b7d2ff5c1fefa5f0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-17445444967583777109681 : Int) * (815307373515670719352284111903031502514225698992283390296482262287809885302924503337106885751127849 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4741133305444301542855386700018801416283845421822210868742956744114463641916937782841689137354248681623647493791708868723 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH1) = N3.frac (-4741133305444301542855386700018801416283845421822210868742956744114463641916937782841689137354248681623647493791708868723) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4741133305444301542855386700018801416283845421822210868742956744114463641916937782841689137354248681623647493791708868723 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH1)) = N3.frac (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P08AtanDown ^ 2)) * q11EdgeS002G002082P08AtanH1)) = q11EdgeS002G002082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P08AtanDown ^ 2) 0 5 q11EdgeS002G002082P08AtanH1 q11EdgeS002G002082P08AtanH0 q11EdgeS002G002082P08AtanH1_exact hBridge33
theorem q11EdgeS002G002082P08AtanP0_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_78e3719ed456105f : q11EdgeS002G002082P08AtanP1 = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP1_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP1 = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78e3719ed456105f
  have hBridge2 : q11EdgeS002G002082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP0 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17445444967583777109681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17445444967583777109681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP0 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 0 q11EdgeS002G002082P08AtanP0 q11EdgeS002G002082P08AtanP1 q11EdgeS002G002082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1f5db4c3973575c5 : q11EdgeS002G002082P08AtanP2 = N3.frac (304343550116994133969209212564841502303921761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP2_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP2 = N3.frac (304343550116994133969209212564841502303921761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5db4c3973575c5
  have hBridge2 : q11EdgeS002G002082P08AtanP1 = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_78e3719ed456105f
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17445444967583777109681 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (304343550116994133969209212564841502303921761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP1 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (304343550116994133969209212564841502303921761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (304343550116994133969209212564841502303921761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (304343550116994133969209212564841502303921761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP1 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 1 q11EdgeS002G002082P08AtanP1 q11EdgeS002G002082P08AtanP2 q11EdgeS002G002082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_205ba6bbd83aab59 : q11EdgeS002G002082P08AtanP3 = N3.frac (5309408654805096373659017995237524001880971910814084235067739668241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP3_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP3 = N3.frac (5309408654805096373659017995237524001880971910814084235067739668241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_205ba6bbd83aab59
  have hBridge2 : q11EdgeS002G002082P08AtanP2 = N3.frac (304343550116994133969209212564841502303921761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1f5db4c3973575c5
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (304343550116994133969209212564841502303921761 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5309408654805096373659017995237524001880971910814084235067739668241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP2 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (5309408654805096373659017995237524001880971910814084235067739668241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5309408654805096373659017995237524001880971910814084235067739668241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5309408654805096373659017995237524001880971910814084235067739668241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP2 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 2 q11EdgeS002G002082P08AtanP2 q11EdgeS002G002082P08AtanP3 q11EdgeS002G002082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9ca4fc64b5811b27 : q11EdgeS002G002082P08AtanP4 = N3.frac (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP4_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP4 = N3.frac (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ca4fc64b5811b27
  have hBridge2 : q11EdgeS002G002082P08AtanP3 = N3.frac (5309408654805096373659017995237524001880971910814084235067739668241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_205ba6bbd83aab59
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5309408654805096373659017995237524001880971910814084235067739668241 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP3 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP3 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 3 q11EdgeS002G002082P08AtanP3 q11EdgeS002G002082P08AtanP4 q11EdgeS002G002082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e1cee8ce4d134149 : q11EdgeS002G002082P08AtanP5 = N3.frac (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP5_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP5 = N3.frac (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1cee8ce4d134149
  have hBridge2 : q11EdgeS002G002082P08AtanP4 = N3.frac (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9ca4fc64b5811b27
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (92624996497815320136417072272582208975656628739472876880862737701875916039818480809341121 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP4 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP4 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 4 q11EdgeS002G002082P08AtanP4 q11EdgeS002G002082P08AtanP5 q11EdgeS002G002082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_04a35c68da3fb437 : q11EdgeS002G002082P08AtanP6 = N3.frac (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanP6_exact : (q11EdgeS002G002082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P08AtanP6 = N3.frac (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04a35c68da3fb437
  have hBridge2 : q11EdgeS002G002082P08AtanP5 = N3.frac (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e1cee8ce4d134149
  have hBridge3 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-132081205959 : Int) * (-132081205959 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17445444967583777109681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P08AtanDown ^ 2) = (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanDown) := pow_two q11EdgeS002G002082P08AtanDown
  have hBridge10 : (q11EdgeS002G002082P08AtanDown ^ 2) = N3.frac (17445444967583777109681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1615884279025277255909058341910753826750543287501495816628895460480036361532659838146335606370353532243360492401 : Int) * (17445444967583777109681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P08AtanP5 * (q11EdgeS002G002082P08AtanDown ^ 2)) = N3.frac (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P08AtanP5 * (q11EdgeS002G002082P08AtanDown ^ 2)) = q11EdgeS002G002082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P08AtanDown ^ 2) 5 q11EdgeS002G002082P08AtanP5 q11EdgeS002G002082P08AtanP6 q11EdgeS002G002082P08AtanP5_exact hBridge19
def q11EdgeS002G002082P08AtanSeries : QI := ⟨((-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519 : Rat) / (5005 * 2 ^ 520)), ((-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G002082P08AtanShifted : QI := ⟨((205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961 : Rat) / (477313995361328125 * 2 ^ 520)), ((205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G002082P08AtanPositive : QI := ⟨((2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Rat) / (477313995361328125 * 2 ^ 520)), ((2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS002G002082P08AtanValue : QI := ⟨((1589203254221 : Rat) / 1099511627776), ((1589203254223 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5aa137e8383d1d75 : q11EdgeS002G002082P08AtanSeries.lo = N3.frac (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43ec3b5e74162585 : q11EdgeS002G002082P08AtanSeries.hi = N3.frac (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanSeries_exact : atser q11EdgeS002G002082P08AtanRatio = q11EdgeS002G002082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P08AtanRatio q11EdgeS002G002082P08AtanDown q11EdgeS002G002082P08AtanUp q11EdgeS002G002082P08AtanH0 q11EdgeS002G002082P08AtanP6 q11EdgeS002G002082P08AtanSeries
    q11EdgeS002G002082P08AtanDown_exact q11EdgeS002G002082P08AtanUp_exact q11EdgeS002G002082P08AtanH0_exact q11EdgeS002G002082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08AtanDown = N3.frac (-132081205959) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P08AtanUp = N3.frac (-66040602979) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P08AtanH0 = N3.frac (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93658042d98c0e64
  have hBridge7 : q11EdgeS002G002082P08AtanP6 = N3.frac (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_04a35c68da3fb437
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-132081205959 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132081205958 rfl
  have hBridge11 : q11EdgeS002G002082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-132081205959 : Int) * (989425069758015505474673494521140770200652884817428841571060895524034870834566922149571771875498816421199073715716076081037 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-130684456419706388269715841888125052148504323435838322936374075275841031009398395861006308204740322877589126149185518460026761571299483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) = N3.frac (-130684456419706388269715841888125052148504323435838322936374075275841031009398395861006308204740322877589126149185518460026761571299483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G002082P08AtanDown) = N3.frac (132081205959) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-132081205959) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (132081205959 : Int) * (28189820263719263023866595748990582567088317495290946579754218257596327116183470167450344845243794236093907037622845223923400744034081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) = N3.frac (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat)) = N3.frac (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-130684456419706388269715841888125052148504323435838322936374075275841031009398395861006308204740322877589126149185518460026761571299483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) - (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat))) = N3.frac (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-130684456419706388269715841888125052148504323435838322936374075275841031009398395861006308204740322877589126149185518460026761571299483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3723345456199495674811016965662619002394986998038306527828583521280618598114565445218341215410219568064136407101262581784606167712459293076288679 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2053841576643682338070041714577543966271028598970430078775172345845785404329616165561812385929045646365289846534450685160404114842403364730479026561948963049689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) + (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat))) = N3.frac (-2053841576643682338070041714577543966271028598970430078775172345845785404329616165561812385929045646365289846534450685160404114842403364730479026561948963049689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-66040602979 : Int) * 1099511627776 - (-132081205959 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G002082P08AtanUp - q11EdgeS002G002082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-2053841576643682338070041714577543966271028598970430078775172345845785404329616165561812385929045646365289846534450685160404114842403364730479026561948963049689 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) + (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P08AtanUp - q11EdgeS002G002082P08AtanDown)) = N3.frac (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G002082P08AtanSeries.lo = N3.frac (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa137e8383d1d75
  have hBridge53 : q11EdgeS002G002082P08AtanSeries.hi = N3.frac (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43ec3b5e74162585
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) - (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat))) = q11EdgeS002G002082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G002082P08AtanDown * q11EdgeS002G002082P08AtanH0) + (((-q11EdgeS002G002082P08AtanDown) * q11EdgeS002G002082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P08AtanUp - q11EdgeS002G002082P08AtanDown)) = q11EdgeS002G002082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8fa29b4e28e61de0 : q11EdgeS002G002082P08AtanShifted.lo = N3.frac (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b57b04ab134d0a1 : q11EdgeS002G002082P08AtanShifted.hi = N3.frac (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanShifted_exact : atanS q11EdgeS002G002082P08AtanReduced = q11EdgeS002G002082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P08AtanReduced q11EdgeS002G002082P08AtanRatio q11EdgeS002G002082P08AtanIndex q11EdgeS002G002082P08AtanSeries q11EdgeS002G002082P08AtanShifted
    q11EdgeS002G002082P08AtanIndex_exact q11EdgeS002G002082P08AtanRatio_exact q11EdgeS002G002082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G002082P08AtanSeries.lo = N3.frac (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5aa137e8383d1d75
  have hBridge9 : q11EdgeS002G002082P08AtanSeries.hi = N3.frac (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_43ec3b5e74162585
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2053841576646549314071315326247148449334588815602274218763661841872213413641002241882360601321863769101155715601860070193872087030377511479617620217617705332519 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G002082P08AtanSeries.lo) = N3.frac (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-2053841576628057986575710173459479072135913801610158345071134165235735323746691180009019459000343514319457069218795751370141474694811647612204188693990980718809 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G002082P08AtanSeries.hi) = N3.frac (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G002082P08AtanShifted.lo = N3.frac (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fa29b4e28e61de0
  have hBridge21 : q11EdgeS002G002082P08AtanShifted.hi = N3.frac (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b57b04ab134d0a1
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G002082P08AtanSeries.lo) = q11EdgeS002G002082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G002082P08AtanSeries.hi) = q11EdgeS002G002082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G002082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_294e7a387866a725 : q11EdgeS002G002082P08AtanPositive.lo = N3.frac (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e24243dc0b28eafb : q11EdgeS002G002082P08AtanPositive.hi = N3.frac (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P08AtanPositive_exact : atanP q11EdgeS002G002082P08AtanMagnitude = q11EdgeS002G002082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P08AtanMagnitude q11EdgeS002G002082P08AtanReduced q11EdgeS002G002082P08AtanShifted q11EdgeS002G002082P08AtanPositive
    q11EdgeS002G002082P08AtanReduced_exact q11EdgeS002G002082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08AtanMagnitude = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (230155736376710269919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201136263266710269918 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P08AtanShifted.lo = N3.frac (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8fa29b4e28e61de0
  have hBridge24 : q11EdgeS002G002082P08AtanShifted.hi = N3.frac (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b57b04ab134d0a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (205486786774972426741360755606341707154021999139242016546196297419144565011318888080979233222251047406413557741511792872078603850214835051224769537173656857924314486275924087 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P08AtanShifted.hi) = N3.frac (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (205486786773208956327202557719243101156730488796499263827751358729560277990794829597229387149632036164255425437837581477635856698450897524341717944006799480300572095490989961 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P08AtanShifted.lo) = N3.frac (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P08AtanPositive.lo = N3.frac (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294e7a387866a725
  have hBridge46 : q11EdgeS002G002082P08AtanPositive.hi = N3.frac (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e24243dc0b28eafb
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P08AtanShifted.hi) = q11EdgeS002G002082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P08AtanShifted.lo) = q11EdgeS002G002082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P08AtanValue_exact : atanI q11EdgeS002G002082P08AtanArgument = q11EdgeS002G002082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P08AtanArgument q11EdgeS002G002082P08AtanMagnitude q11EdgeS002G002082P08AtanPositive q11EdgeS002G002082P08AtanValue
    q11EdgeS002G002082P08AtanMagnitude_exact q11EdgeS002G002082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08AtanArgument = N3.frac (230155736376710269919) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (230155736376710269919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230155736376710269919 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P08AtanPositive.lo = N3.frac (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_294e7a387866a725
  have hBridge10 : q11EdgeS002G002082P08AtanPositive.hi = N3.frac (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e24243dc0b28eafb
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1589203254221 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 236069507869356308555615258224854000673354770882501449726244095345700481964346112194679445356850223401767560451019004379192328052579870692221843357125611030328577462766665728 rfl
  have hInt13 : (2367999099720638343255635758600924788060359424630972045441335072211146229898092406653310316522180880536550534036027439840169086756422064438453427349339114713574009928406966153 : Int) * 1099511627776 < ((1589203254221 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1402262491382662697385986185037359375011074573162052477410143234386414483136193502524397235852264807252251224954824811160920908848635768530969084701357076969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P08AtanPositive.lo) = N3.frac (1589203254221) 1099511627776 := root129_rdn_cert (1589203254221 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1589203254223 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 536693743230059754908005123251803101510884818179524711443633663770094837270321033674691234875386410736539186956188573200542583066382996901211977321553685379257458715938258943 rfl
  have hInt17 : (2367999099722401813677985616484283489087358942190025865038202157620953286554298401785720737420302589852304049745747226387881927835215221043037045127012050287313706959484313719 : Int) * 1099511627776 ≤ (1589203254223 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1101638256021959251033596320010410274173544525865029215692753665962020127830218581044385446333728619917479598449655242339570653834832642321978950736929002620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS002G002082P08AtanPositive.hi) = N3.frac (1589203254223) 1099511627776 := root129_rup_cert (1589203254223 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P08AtanValue.lo = N3.frac (1589203254221) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P08AtanValue.hi = N3.frac (1589203254223) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1589203254221 : Int) * 1099511627776 = (1589203254221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P08AtanPositive.lo) = q11EdgeS002G002082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1589203254223 : Int) * 1099511627776 = (1589203254223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P08AtanPositive.hi) = q11EdgeS002G002082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P08 : EV := ⟨⟨((-424346322225 : Rat) / 549755813888), ((-848692642361 : Rat) / 1099511627776)⟩, ⟨((79339966743 : Rat) / 549755813888), ((39669983827 : Rat) / 274877906944)⟩, ⟨((1589203254221 : Rat) / 1099511627776), ((1589203254223 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P08AtU_exact : edge q11EdgeS002G002082P08U q11EdgeS002G002082Y = q11EdgeS002G002082P08 := by
  refine q11Edge082_exact q11EdgeS002G002082P08U q11EdgeS002G002082Y q11EdgeS002G002082P08LogArgument q11EdgeS002G002082P08AtanArgument q11EdgeS002G002082P08LogValue q11EdgeS002G002082P08AtanValue q11EdgeS002G002082P08
    q11EdgeS002G002082P08LogArgument_exact q11EdgeS002G002082P08AtanArgument_exact q11EdgeS002G002082P08LogValue_exact q11EdgeS002G002082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P08U = N3.frac (230155736376710269919) (200802930740815405000) := rfl
  have hBridge5 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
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
  have hInt17 : 0 < (200802930740815405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200802930740815404999 rfl
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (230155736376710269919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230155736376710269919 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P08LogValue.lo = N3.frac (79339966743) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G002082P08LogValue.hi = N3.frac (39669983827) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79339966743 : Int) * (549755813888 : Int) = (79339966743 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) = N3.frac (79339966743) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39669983827 : Int) * (274877906944 : Int) = (39669983827 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) = N3.frac (39669983827) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P08AtanValue.lo = N3.frac (1589203254221) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P08AtanValue.hi = N3.frac (1589203254223) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79339966743 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470415847145 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470415847145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230155736376710269919 : Int) * (-470415847145 : Int) * (22078515724102533551308668928000 : Int) = (-21653781140586290894433599106251 : Int) * 200802930740815405000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) - (1 : Rat))) = N3.frac (-21653781140586290894433599106251) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1589203254221 : Int) * (344976808189102086739197952 : Int) = (72059126722173130464546875 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.lo) = N3.frac (72059126722173130464546875) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (22078515724102533551308668928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21653781140586290894433599106251 : Int) * 344976808189102086739197952 + (72059126722173130464546875 : Int) * 22078515724102533551308668928000) * (22078515724102533551308668928000 : Int) = (-17041997030367210544702599106251 : Int) * 22078515724102533551308668928000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.lo)) = N3.frac (-17041997030367210544702599106251) (22078515724102533551308668928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39669983827 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-235207923117 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) - (1 : Rat)) = N3.frac (-235207923117) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230155736376710269919 : Int) * (-235207923117 : Int) * (55196289310256333878271672320000 : Int) = (-54134452746629789316492469817523 : Int) * 200802930740815405000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) - (1 : Rat))) = N3.frac (-54134452746629789316492469817523) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1589203254223 : Int) * (344976808189102086739197952 : Int) = (72059126722263816318015625 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.hi) = N3.frac (72059126722263816318015625) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55196289310256333878271672320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-54134452746629789316492469817523 : Int) * 344976808189102086739197952 + (72059126722263816318015625 : Int) * 55196289310256333878271672320000) * (55196289310256333878271672320000 : Int) = (-42604992471067578705609969817523 : Int) * 55196289310256333878271672320000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.hi)) = N3.frac (-42604992471067578705609969817523) (55196289310256333878271672320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (22078515724102533551308668928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-848692644450 : Int) * 22078515724102533551308668928000 ≤ (-17041997030367210544702599106251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6676033582537633581866862772224 rfl
  have hInt80 : (-17041997030367210544702599106251 : Int) * 1099511627776 < ((-848692644450 : Int)+1) * 22078515724102533551308668928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15402482141564899969441806155775 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.lo))) = N3.frac (-848692644450) 1099511627776 := root129_rdn_cert (-848692644450 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55196289310256333878271672320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-848692642361 : Int)-1) * 55196289310256333878271672320000 < (-42604992471067578705609969817523 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51124379593071821914471401521151 rfl
  have hInt84 : (-42604992471067578705609969817523 : Int) * 1099511627776 ≤ (-848692642361 : Int) * 55196289310256333878271672320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4071909717184511963800270798848 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.hi))) = N3.frac (-848692642361) 1099511627776 := root129_rup_cert (-848692642361 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P08.g.lo = N3.frac (-424346322225) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-848692644450 : Int) * 549755813888 = (-424346322225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.lo))) = q11EdgeS002G002082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P08.g.hi = N3.frac (-848692642361) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-848692642361 : Int) * 1099511627776 = (-848692642361 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P08AtanValue.hi))) = q11EdgeS002G002082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P08.l.lo = N3.frac (79339966743) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79339966743 : Int) * 549755813888 = (79339966743 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.lo) = q11EdgeS002G002082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P08.l.hi = N3.frac (39669983827) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39669983827 : Int) * 274877906944 = (39669983827 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P08LogValue.hi) = q11EdgeS002G002082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P08.a.lo = N3.frac (1589203254221) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1589203254221 : Int) * 1099511627776 = (1589203254221 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P08AtanValue.lo = q11EdgeS002G002082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P08.a.hi = N3.frac (1589203254223) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1589203254223 : Int) * 1099511627776 = (1589203254223 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P08AtanValue.hi = q11EdgeS002G002082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P08_exact : edge (q11EdgeS002G002082X - pinnedEdge 8) q11EdgeS002G002082Y = q11EdgeS002G002082P08 := by
  rw [q11EdgeS002G002082P08U_exact]
  exact q11EdgeS002G002082P08AtU_exact

end Li2Lean.P0.Q11Data
end
