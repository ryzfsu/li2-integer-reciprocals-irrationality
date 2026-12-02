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
def q11EdgeS002G002082P02U : Rat := ((380757934432321823669 : Rat) / 200802930740815405000)
def q11EdgeS002G002082P02LogArgument : Rat := ((145818734452750298065643638912489928621561 : Rat) / 40321816994100708375080764285314025000000)
def q11EdgeS002G002082P02AtanArgument : Rat := ((380757934432321823669 : Rat) / 29019473110000000000)
theorem q11EdgeS002G002082P02U_exact : q11EdgeS002G002082X - pinnedEdge 2 = q11EdgeS002G002082P02U := by
  have hBridge1 : q11EdgeS002G002082X = N3.frac (481159399802729526169) (200802930740815405000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481159399802729526169 : Int) * 32 - (16 : Int) * 200802930740815405000) * (200802930740815405000 : Int) = (380757934432321823669 : Int) * 200802930740815405000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G002082X - pinnedEdge 2) = N3.frac (380757934432321823669) (200802930740815405000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G002082P02U = N3.frac (380757934432321823669) (200802930740815405000) := rfl
  have hInt9 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380757934432321823669 : Int) * 200802930740815405000 = (380757934432321823669 : Int) * 200802930740815405000 := rfl
  have hBridge12 : (q11EdgeS002G002082X - pinnedEdge 2) = q11EdgeS002G002082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G002082P02LogArgument_exact : q11EdgeS002G002082P02U ^ 2 + q11EdgeS002G002082Y ^ 2 = q11EdgeS002G002082P02LogArgument := by
  have hBridge1 : q11EdgeS002G002082P02U = N3.frac (380757934432321823669) (200802930740815405000) := rfl
  have hInt2 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380757934432321823669 : Int) * (380757934432321823669 : Int) * (40321816994100708375080764285314025000000 : Int) = (144976604633168284993543638912489928621561 : Int) * 200802930740815405000 * 200802930740815405000 := rfl
  have hBridge6 : (q11EdgeS002G002082P02U * q11EdgeS002G002082P02U) = N3.frac (144976604633168284993543638912489928621561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02U ^ 2) = (q11EdgeS002G002082P02U * q11EdgeS002G002082P02U) := pow_two q11EdgeS002G002082P02U
  have hBridge8 : (q11EdgeS002G002082P02U ^ 2) = N3.frac (144976604633168284993543638912489928621561) (40321816994100708375080764285314025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144976604633168284993543638912489928621561 : Int) * 1612872679764028335003230571412561 + (33685192783280522884000000000000 : Int) * 40321816994100708375080764285314025000000) * (40321816994100708375080764285314025000000 : Int) = (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 * 1612872679764028335003230571412561 := rfl
  have hBridge21 : ((q11EdgeS002G002082P02U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G002082P02LogArgument = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := rfl
  have hInt23 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 = (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 := rfl
  have hBridge26 : ((q11EdgeS002G002082P02U ^ 2) + (q11EdgeS002G002082Y ^ 2)) = q11EdgeS002G002082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G002082P02AtanArgument_exact : q11EdgeS002G002082P02U / q11EdgeS002G002082Y = q11EdgeS002G002082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G002082P02U = N3.frac (380757934432321823669) (200802930740815405000) := rfl
  have hBridge2 : q11EdgeS002G002082Y = N3.frac (5803894622000000) (40160586148163081) := rfl
  have hInt3 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5803894622000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380757934432321823669 : Int) * 40160586148163081 * (29019473110000000000 : Int) = (380757934432321823669 : Int) * 200802930740815405000 * (5803894622000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G002082P02U / q11EdgeS002G002082Y) = N3.frac (380757934432321823669) (29019473110000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G002082P02AtanArgument = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hInt10 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380757934432321823669 : Int) * 29019473110000000000 = (380757934432321823669 : Int) * 29019473110000000000 := rfl
  have hBridge13 : (q11EdgeS002G002082P02U / q11EdgeS002G002082Y) = q11EdgeS002G002082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G002082P02LogK : Int := 2
def q11EdgeS002G002082P02LogDown : Rat := ((994061069357 : Rat) / 1099511627776)
def q11EdgeS002G002082P02LogUp : Rat := ((497030534679 : Rat) / 549755813888)
def q11EdgeS002G002082P02LogY : Rat := ((-105450558419 : Rat) / 2093572697133)
theorem q11EdgeS002G002082P02LogK_exact : logRed q11EdgeS002G002082P02LogArgument = q11EdgeS002G002082P02LogK := by
  have hBridge1 : q11EdgeS002G002082P02LogArgument = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := rfl
  have hInt2 : (40321816994100708375080764285314025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (10445487455895347781317580035631608156041 : Int) * 145818734452750298065643638912489928621561 + (-37774779886124240176834766028740195102485 : Int) * 40321816994100708375080764285314025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G002082P02LogArgument.num = (145818734452750298065643638912489928621561 : Int) ∧ q11EdgeS002G002082P02LogArgument.den = (40321816994100708375080764285314025000000 : Nat) := N3.canonical hInt2 (10445487455895347781317580035631608156041) (-37774779886124240176834766028740195102485) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145818734452750298065643638912489928621561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145818734452750298065643638912489928621561 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145818734452750298065643638912489928621561 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40321816994100708375080764285314025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40321816994100708375080764285314025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40321816994100708375080764285314025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145818734452750298065643638912489928621561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G002082P02LogArgument / pow2z (2 : Int)) = N3.frac (145818734452750298065643638912489928621561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (161287267976402833500323057141256100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161287267976402833500323057141256099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (145818734452750298065643638912489928621561 : Int) * 3 ≤ (4 : Int) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207692868547360439804361311827554614135317 rfl
  have hBridge42 : (q11EdgeS002G002082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (161287267976402833500323057141256100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161287267976402833500323057141256099999999 rfl
  have hInt45 : (2 : Int) * 161287267976402833500323057141256100000000 ≤ (145818734452750298065643638912489928621561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114881667405445227196284802454957585864683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G002082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G002082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G002082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145818734452750298065643638912489928621561 : Int) - (Nat.log2 40321816994100708375080764285314025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G002082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G002082P02LogDown_exact : rdn (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK) = q11EdgeS002G002082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogArgument = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145818734452750298065643638912489928621561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK) = N3.frac (145818734452750298065643638912489928621561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (994061069357 : Int) * 161287267976402833500323057141256100000000 ≤ (145818734452750298065643638912489928621561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87750674689059935011321667699259300078336 rfl
  have hInt18 : (145818734452750298065643638912489928621561 : Int) * 1099511627776 < ((994061069357 : Int)+1) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73536593287342898489001389441996799921663 rfl
  have hBridge19 : (rdn (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK)) = N3.frac (994061069357) 1099511627776 := root129_rdn_cert (994061069357 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P02LogDown = N3.frac (994061069357) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994061069357 : Int) * 1099511627776 = (994061069357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK)) = q11EdgeS002G002082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P02LogUp_exact : rup (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK) = q11EdgeS002G002082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G002082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G002082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G002082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogArgument = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := rfl
  have hInt10 : (40321816994100708375080764285314025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (161287267976402833500323057141256100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145818734452750298065643638912489928621561 : Int) * 1 * (161287267976402833500323057141256100000000 : Int) = (145818734452750298065643638912489928621561 : Int) * 40321816994100708375080764285314025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK) = N3.frac (145818734452750298065643638912489928621561) (161287267976402833500323057141256100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (161287267976402833500323057141256100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((994061069358 : Int)-1) * 161287267976402833500323057141256100000000 < (145818734452750298065643638912489928621561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87750674689059935011321667699259300078335 rfl
  have hInt18 : (145818734452750298065643638912489928621561 : Int) * 1099511627776 ≤ (994061069358 : Int) * 161287267976402833500323057141256100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73536593287342898489001389441996799921664 rfl
  have hBridge19 : (rup (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK)) = N3.frac (994061069358) 1099511627776 := root129_rup_cert (994061069358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G002082P02LogUp = N3.frac (497030534679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (994061069358 : Int) * 549755813888 = (497030534679 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G002082P02LogArgument / pow2z q11EdgeS002G002082P02LogK)) = q11EdgeS002G002082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G002082P02LogY_exact : logCoordinate q11EdgeS002G002082P02LogDown = q11EdgeS002G002082P02LogY := by
  have hBridge1 : q11EdgeS002G002082P02LogDown = N3.frac (994061069357) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((994061069357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-105450558419 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G002082P02LogDown - (1 : Rat)) = N3.frac (-105450558419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((994061069357 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2093572697133 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G002082P02LogDown + (1 : Rat)) = N3.frac (2093572697133) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-105450558419 : Int) * 1099511627776 * (2093572697133 : Int) = (-105450558419 : Int) * 1099511627776 * (2093572697133 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G002082P02LogDown - (1 : Rat)) / (q11EdgeS002G002082P02LogDown + (1 : Rat))) = N3.frac (-105450558419) (2093572697133) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G002082P02LogDown = ((q11EdgeS002G002082P02LogDown - (1 : Rat)) / (q11EdgeS002G002082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G002082P02LogDown = N3.frac (-105450558419) (2093572697133) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt23 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-105450558419 : Int) * 2093572697133 = (-105450558419 : Int) * 2093572697133 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G002082P02LogDown = q11EdgeS002G002082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G002082P02LogH0 : Rat := ((23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604 : Rat) / 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995)
def q11EdgeS002G002082P02LogH1 : Rat := ((1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969 : Rat) / 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955)
def q11EdgeS002G002082P02LogH2 : Rat := ((240570894742636851016790127534896175503393977767577615001335801328453069344 : Rat) / 1200674371910662620568828627614691528698409054125907894007409095619555785595)
def q11EdgeS002G002082P02LogH3 : Rat := ((7842219566195614833067441044864249306481137990245 : Rat) / 54787204929629602888117670447406045931433858072871)
def q11EdgeS002G002082P02LogH4 : Rat := ((596464091387976493785588 : Rat) / 5357057002220909512290731)
def q11EdgeS002G002082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P02LogP1 : Rat := ((11119820270878931779561 : Rat) / 4383046638180744146419689)
def q11EdgeS002G002082P02LogP2 : Rat := ((123650402856649999737391680076062266297352721 : Rat) / 19211097832467523090638663663376145975957326856721)
def q11EdgeS002G002082P02LogP3 : Rat := ((1374970256187722840001572623291268182597169629869629571451835535481 : Rat) / 84203137770358157806125644014536808506122193406232501657662456056436379769)
def q11EdgeS002G002082P02LogP4 : Rat := ((15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841 : Rat) / 369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841)
def q11EdgeS002G002082P02LogP5 : Rat := ((170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801 : Rat) / 1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449)
def q11EdgeS002G002082P02LogP6 : Rat := ((1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361 : Rat) / 7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361)
theorem q11EdgeS002G002082P02LogH6_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 6 0 = q11EdgeS002G002082P02LogH6 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G002082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G002082P02LogH5_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 5 1 = q11EdgeS002G002082P02LogH5 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4383046638180744146419689 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH6)) = q11EdgeS002G002082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 5 0 q11EdgeS002G002082P02LogH6 q11EdgeS002G002082P02LogH5 q11EdgeS002G002082P02LogH6_exact hBridge32
theorem q11EdgeS002G002082P02LogH4_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 4 2 = q11EdgeS002G002082P02LogH4 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH4 = N3.frac (596464091387976493785588) (5357057002220909512290731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48213513019988185610616579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (1 : Int) * (48213513019988185610616579 : Int) = (11119820270878931779561 : Int) * 4383046638180744146419689 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH5) = N3.frac (11119820270878931779561) (48213513019988185610616579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48213513019988185610616579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5357057002220909512290731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48213513019988185610616579 + (11119820270878931779561 : Int) * 9) * (5357057002220909512290731 : Int) = (596464091387976493785588 : Int) * 9 * 48213513019988185610616579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH5)) = N3.frac (596464091387976493785588) (5357057002220909512290731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5357057002220909512290731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5357057002220909512290731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (596464091387976493785588 : Int) * 5357057002220909512290731 = (596464091387976493785588 : Int) * 5357057002220909512290731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH5)) = q11EdgeS002G002082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 4 1 q11EdgeS002G002082P02LogH5 q11EdgeS002G002082P02LogH4 q11EdgeS002G002082P02LogH5_exact hBridge32
theorem q11EdgeS002G002082P02LogH3_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 3 3 = q11EdgeS002G002082P02LogH3 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH3 = N3.frac (7842219566195614833067441044864249306481137990245) (54787204929629602888117670447406045931433858072871) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH4 = N3.frac (596464091387976493785588) (5357057002220909512290731) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5357057002220909512290731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7826743561375657555445381492486577990204836867553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (596464091387976493785588 : Int) * (7826743561375657555445381492486577990204836867553 : Int) = (2210857831422468231722793196810188039471588956 : Int) * 4383046638180744146419689 * 5357057002220909512290731 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH4) = N3.frac (2210857831422468231722793196810188039471588956) (7826743561375657555445381492486577990204836867553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7826743561375657555445381492486577990204836867553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54787204929629602888117670447406045931433858072871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7826743561375657555445381492486577990204836867553 + (2210857831422468231722793196810188039471588956 : Int) * 7) * (54787204929629602888117670447406045931433858072871 : Int) = (7842219566195614833067441044864249306481137990245 : Int) * 7 * 7826743561375657555445381492486577990204836867553 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH4)) = N3.frac (7842219566195614833067441044864249306481137990245) (54787204929629602888117670447406045931433858072871) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54787204929629602888117670447406045931433858072871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54787204929629602888117670447406045931433858072871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7842219566195614833067441044864249306481137990245 : Int) * 54787204929629602888117670447406045931433858072871 = (7842219566195614833067441044864249306481137990245 : Int) * 54787204929629602888117670447406045931433858072871 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH4)) = q11EdgeS002G002082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 3 2 q11EdgeS002G002082P02LogH4 q11EdgeS002G002082P02LogH3 q11EdgeS002G002082P02LogH4_exact hBridge32
theorem q11EdgeS002G002082P02LogH2_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 2 4 = q11EdgeS002G002082P02LogH2 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH2 = N3.frac (240570894742636851016790127534896175503393977767577615001335801328453069344) (1200674371910662620568828627614691528698409054125907894007409095619555785595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH3 = N3.frac (7842219566195614833067441044864249306481137990245) (54787204929629602888117670447406045931433858072871) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54787204929629602888117670447406045931433858072871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (240134874382132524113765725522938305739681810825181578801481819123911157119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (7842219566195614833067441044864249306481137990245 : Int) * (240134874382132524113765725522938305739681810825181578801481819123911157119 : Int) = (87204072100865380604880402391573952742433388479207239970796440908382445 : Int) * 4383046638180744146419689 * 54787204929629602888117670447406045931433858072871 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH3) = N3.frac (87204072100865380604880402391573952742433388479207239970796440908382445) (240134874382132524113765725522938305739681810825181578801481819123911157119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (240134874382132524113765725522938305739681810825181578801481819123911157119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1200674371910662620568828627614691528698409054125907894007409095619555785595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 240134874382132524113765725522938305739681810825181578801481819123911157119 + (87204072100865380604880402391573952742433388479207239970796440908382445 : Int) * 5) * (1200674371910662620568828627614691528698409054125907894007409095619555785595 : Int) = (240570894742636851016790127534896175503393977767577615001335801328453069344 : Int) * 5 * 240134874382132524113765725522938305739681810825181578801481819123911157119 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH3)) = N3.frac (240570894742636851016790127534896175503393977767577615001335801328453069344) (1200674371910662620568828627614691528698409054125907894007409095619555785595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1200674371910662620568828627614691528698409054125907894007409095619555785595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1200674371910662620568828627614691528698409054125907894007409095619555785595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (240570894742636851016790127534896175503393977767577615001335801328453069344 : Int) * 1200674371910662620568828627614691528698409054125907894007409095619555785595 = (240570894742636851016790127534896175503393977767577615001335801328453069344 : Int) * 1200674371910662620568828627614691528698409054125907894007409095619555785595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH3)) = q11EdgeS002G002082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 2 3 q11EdgeS002G002082P02LogH3 q11EdgeS002G002082P02LogH2 q11EdgeS002G002082P02LogH3_exact hBridge32
theorem q11EdgeS002G002082P02LogH1_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 1 5 = q11EdgeS002G002082P02LogH1 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH1 = N3.frac (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969) (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH2 = N3.frac (240570894742636851016790127534896175503393977767577615001335801328453069344) (1200674371910662620568828627614691528698409054125907894007409095619555785595) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1200674371910662620568828627614691528698409054125907894007409095619555785595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (240570894742636851016790127534896175503393977767577615001335801328453069344 : Int) * (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) = (2675105111942655093812200797064188203792420249438409955964657383890137573488884006981794454877984 : Int) * 4383046638180744146419689 * 1200674371910662620568828627614691528698409054125907894007409095619555785595 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH2) = N3.frac (2675105111942655093812200797064188203792420249438409955964657383890137573488884006981794454877984) (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 + (2675105111942655093812200797064188203792420249438409955964657383890137573488884006981794454877984 : Int) * 3) * (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) = (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969 : Int) * 3 * 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH2)) = N3.frac (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969) (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969 : Int) * 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 = (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969 : Int) * 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH2)) = q11EdgeS002G002082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 1 4 q11EdgeS002G002082P02LogH2 q11EdgeS002G002082P02LogH1 q11EdgeS002G002082P02LogH2_exact hBridge32
theorem q11EdgeS002G002082P02LogH0_exact : hsum (q11EdgeS002G002082P02LogY ^ 2) 0 6 = q11EdgeS002G002082P02LogH0 := by
  have hBridge1 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt2 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge6 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge8 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G002082P02LogH0 = N3.frac (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604) (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G002082P02LogH1 = N3.frac (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969) (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955) := rfl
  have hInt19 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11119820270878931779561 : Int) * (1756879028229544755065633165459189759320833378895548854143096784030553586204848232976382836111737969 : Int) * (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) = (19536179031588970791006206980424092970942491652816361729529914434748568551333294303043461969971250342443337696933701851609 : Int) * 4383046638180744146419689 * 5262611769352806299915462893986376713351122875938331332561396379939990345894078046908203124970579955 := rfl
  have hBridge23 : ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH1) = N3.frac (19536179031588970791006206980424092970942491652816361729529914434748568551333294303043461969971250342443337696933701851609) (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 + (19536179031588970791006206980424092970942491652816361729529914434748568551333294303043461969971250342443337696933701851609 : Int) * 1) * (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) = (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604 : Int) * 1 * 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH1)) = N3.frac (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604) (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604 : Int) * 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 = (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604 : Int) * 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G002082P02LogY ^ 2) * q11EdgeS002G002082P02LogH1)) = q11EdgeS002G002082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 0 5 q11EdgeS002G002082P02LogH1 q11EdgeS002G002082P02LogH0 q11EdgeS002G002082P02LogH1_exact hBridge32
theorem q11EdgeS002G002082P02LogP0_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P02LogP0 := by
  have hBridge1 : q11EdgeS002G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G002082P02LogP1_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P02LogP1 := by
  have hBridge1 : q11EdgeS002G002082P02LogP1 = N3.frac (11119820270878931779561) (4383046638180744146419689) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11119820270878931779561 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 1 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP0 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11119820270878931779561 : Int) * 4383046638180744146419689 = (11119820270878931779561 : Int) * 4383046638180744146419689 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP0 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 0 q11EdgeS002G002082P02LogP0 q11EdgeS002G002082P02LogP1 q11EdgeS002G002082P02LogP0_exact hBridge19
theorem q11EdgeS002G002082P02LogP2_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P02LogP2 := by
  have hBridge1 : q11EdgeS002G002082P02LogP2 = N3.frac (123650402856649999737391680076062266297352721) (19211097832467523090638663663376145975957326856721) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP1 = N3.frac (11119820270878931779561) (4383046638180744146419689) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19211097832467523090638663663376145975957326856721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11119820270878931779561 : Int) * (11119820270878931779561 : Int) * (19211097832467523090638663663376145975957326856721 : Int) = (123650402856649999737391680076062266297352721 : Int) * 4383046638180744146419689 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP1 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (123650402856649999737391680076062266297352721) (19211097832467523090638663663376145975957326856721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19211097832467523090638663663376145975957326856721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19211097832467523090638663663376145975957326856721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (123650402856649999737391680076062266297352721 : Int) * 19211097832467523090638663663376145975957326856721 = (123650402856649999737391680076062266297352721 : Int) * 19211097832467523090638663663376145975957326856721 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP1 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 1 q11EdgeS002G002082P02LogP1 q11EdgeS002G002082P02LogP2 q11EdgeS002G002082P02LogP1_exact hBridge19
theorem q11EdgeS002G002082P02LogP3_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P02LogP3 := by
  have hBridge1 : q11EdgeS002G002082P02LogP3 = N3.frac (1374970256187722840001572623291268182597169629869629571451835535481) (84203137770358157806125644014536808506122193406232501657662456056436379769) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP2 = N3.frac (123650402856649999737391680076062266297352721) (19211097832467523090638663663376145975957326856721) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (19211097832467523090638663663376145975957326856721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (84203137770358157806125644014536808506122193406232501657662456056436379769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (123650402856649999737391680076062266297352721 : Int) * (11119820270878931779561 : Int) * (84203137770358157806125644014536808506122193406232501657662456056436379769 : Int) = (1374970256187722840001572623291268182597169629869629571451835535481 : Int) * 19211097832467523090638663663376145975957326856721 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP2 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (1374970256187722840001572623291268182597169629869629571451835535481) (84203137770358157806125644014536808506122193406232501657662456056436379769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (84203137770358157806125644014536808506122193406232501657662456056436379769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (84203137770358157806125644014536808506122193406232501657662456056436379769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1374970256187722840001572623291268182597169629869629571451835535481 : Int) * 84203137770358157806125644014536808506122193406232501657662456056436379769 = (1374970256187722840001572623291268182597169629869629571451835535481 : Int) * 84203137770358157806125644014536808506122193406232501657662456056436379769 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP2 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 2 q11EdgeS002G002082P02LogP2 q11EdgeS002G002082P02LogP3 q11EdgeS002G002082P02LogP2_exact hBridge19
theorem q11EdgeS002G002082P02LogP4_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P02LogP4 := by
  have hBridge1 : q11EdgeS002G002082P02LogP4 = N3.frac (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841) (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP3 = N3.frac (1374970256187722840001572623291268182597169629869629571451835535481) (84203137770358157806125644014536808506122193406232501657662456056436379769) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (84203137770358157806125644014536808506122193406232501657662456056436379769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1374970256187722840001572623291268182597169629869629571451835535481 : Int) * (11119820270878931779561 : Int) * (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 : Int) = (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841 : Int) * 84203137770358157806125644014536808506122193406232501657662456056436379769 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP3 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841) (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841 : Int) * 369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 = (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841 : Int) * 369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP3 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 3 q11EdgeS002G002082P02LogP3 q11EdgeS002G002082P02LogP4 q11EdgeS002G002082P02LogP3_exact hBridge19
theorem q11EdgeS002G002082P02LogP5_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P02LogP5 := by
  have hBridge1 : q11EdgeS002G002082P02LogP5 = N3.frac (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801) (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP4 = N3.frac (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841) (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15289422126611838415505973395794145152678041515415332959604631335811959609470212686103841 : Int) * (11119820270878931779561 : Int) * (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 : Int) = (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801 : Int) * 369066279928638363890175319838005639637611214676194664880929096775012309971792486406549310062871841 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP4 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801) (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801 : Int) * 1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 = (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801 : Int) * 1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP4 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 4 q11EdgeS002G002082P02LogP4 q11EdgeS002G002082P02LogP5 q11EdgeS002G002082P02LogP4_exact hBridge19
theorem q11EdgeS002G002082P02LogP6_exact : (q11EdgeS002G002082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P02LogP6 := by
  have hBridge1 : q11EdgeS002G002082P02LogP6 = N3.frac (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361) (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361) := rfl
  have hBridge2 : q11EdgeS002G002082P02LogP5 = N3.frac (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801) (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449) := rfl
  have hBridge3 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hInt4 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge8 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge10 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge9.trans hBridge8
  have hInt11 : (1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (170015626093523186232910277466662915749062401018884989987042906526049640920770705236566947101275476865767393801 : Int) * (11119820270878931779561 : Int) * (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 : Int) = (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361 : Int) * 1617634717507091830504645276827682605715772350324567821910433832245991531622842138179633713056809972001601808599969406077449 * 4383046638180744146419689 := rfl
  have hBridge15 : (q11EdgeS002G002082P02LogP5 * (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361) (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361 : Int) * 7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 = (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361 : Int) * 7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 := rfl
  have hBridge19 : (q11EdgeS002G002082P02LogP5 * (q11EdgeS002G002082P02LogY ^ 2)) = q11EdgeS002G002082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02LogY ^ 2) 5 q11EdgeS002G002082P02LogP5 q11EdgeS002G002082P02LogP6 q11EdgeS002G002082P02LogP5_exact hBridge19
def q11EdgeS002G002082P02LogPositive : QI := ⟨((1413390991631 : Rat) / 1099511627776), ((1413390991633 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P02LogPositive_exact : logPos q11EdgeS002G002082P02LogArgument q11EdgeS002G002082P02LogK = q11EdgeS002G002082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G002082P02LogArgument q11EdgeS002G002082P02LogK q11EdgeS002G002082P02LogDown q11EdgeS002G002082P02LogUp q11EdgeS002G002082P02LogY q11EdgeS002G002082P02LogH0 q11EdgeS002G002082P02LogP6 q11EdgeS002G002082P02LogPositive
    q11EdgeS002G002082P02LogDown_exact q11EdgeS002G002082P02LogUp_exact q11EdgeS002G002082P02LogY_exact q11EdgeS002G002082P02LogH0_exact q11EdgeS002G002082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02LogDown = N3.frac (994061069357) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P02LogUp = N3.frac (497030534679) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P02LogY = N3.frac (-105450558419) (2093572697133) := rfl
  have hBridge7 : q11EdgeS002G002082P02LogH0 = N3.frac (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604) (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995) := rfl
  have hBridge8 : q11EdgeS002G002082P02LogP6 = N3.frac (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361) (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (994061069357 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 994061069356 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G002082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2093572697133 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2093572697132 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-105450558419 : Int) * 1 < (0 : Int) * 2093572697133 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105450558418 rfl
  have hBridge16 : q11EdgeS002G002082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G002082P02LogY) = N3.frac (105450558419) (2093572697133) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-105450558419) (2093572697133))
  have hInt18 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-105450558419 : Int) * (23085809002743824331690577746930713100399548227762394563044975300164627815765934153531153814817076406661580238103904862585604 : Int) * (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) = (-2434411450893713778980410901734578559739011172632866305521702146414422145803818008687044250485842823419453567661031749504101401990400076 : Int) * 2093572697133 * 23066272823712235360899571539950289007428605736109578201315445385729879247214600859228110352847105156319136900406971160733995 := rfl
  have hBridge22 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0) = N3.frac (-2434411450893713778980410901734578559739011172632866305521702146414422145803818008687044250485842823419453567661031749504101401990400076) (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2434411450893713778980410901734578559739011172632866305521702146414422145803818008687044250485842823419453567661031749504101401990400076 : Int) * (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) = (-4868822901787427557960821803469157119478022345265732611043404292828844291607636017374088500971685646838907135322063499008202803980800152 : Int) * 1 * 48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) = N3.frac (-4868822901787427557960821803469157119478022345265732611043404292828844291607636017374088500971685646838907135322063499008202803980800152) (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14843783002033715743005572513908456031791465229023772657134945351916795357142474452347952234767866950306528399056916754381266373540501818813689683667438766234013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105450558419 : Int) * (1890543205400932178783258565157029185801546635736114393901430753165385368302010143409690326149993558811913340067949968425402009901361 : Int) * (14843783002033715743005572513908456031791465229023772657134945351916795357142474452347952234767866950306528399056916754381266373540501818813689683667438766234013 : Int) = (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 2093572697133 * 7090168410373916595085325382786126273159412736979140477927583361272898167764545983680865522358458534976229399071628342077456794443570289430792493361 := rfl
  have hBridge32 : ((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) = N3.frac (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259) (14843783002033715743005572513908456031791465229023772657134945351916795357142474452347952234767866950306528399056916754381266373540501818813689683667438766234013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2093572697133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-105450558419 : Int) * (-105450558419 : Int) * (4383046638180744146419689 : Int) = (11119820270878931779561 : Int) * 2093572697133 * 2093572697133 := rfl
  have hBridge37 : (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) = N3.frac (11119820270878931779561) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G002082P02LogY ^ 2) = (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogY) := pow_two q11EdgeS002G002082P02LogY
  have hBridge39 : (q11EdgeS002G002082P02LogY ^ 2) = N3.frac (11119820270878931779561) (4383046638180744146419689) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4383046638180744146419689 - (11119820270878931779561 : Int) * 1) * (4383046638180744146419689 : Int) = (4371926817909865214640128 : Int) * 1 * 4383046638180744146419689 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2)) = N3.frac (4371926817909865214640128) (4383046638180744146419689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14843783002033715743005572513908456031791465229023772657134945351916795357142474452347952234767866950306528399056916754381266373540501818813689683667438766234013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4383046638180744146419689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14806124219741804380575910437829976606152514624880741050752965394821665705363817550190771762908455535244234667190117847637396597464616979733974178883359553355776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4371926817909865214640128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 4383046638180744146419689 * (14806124219741804380575910437829976606152514624880741050752965394821665705363817550190771762908455535244234667190117847637396597464616979733974178883359553355776 : Int) = (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 14843783002033715743005572513908456031791465229023772657134945351916795357142474452347952234767866950306528399056916754381266373540501818813689683667438766234013 * (4371926817909865214640128 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))) = N3.frac (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259) (14806124219741804380575910437829976606152514624880741050752965394821665705363817550190771762908455535244234667190117847637396597464616979733974178883359553355776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14806124219741804380575910437829976606152514624880741050752965394821665705363817550190771762908455535244234667190117847637396597464616979733974178883359553355776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * (7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 : Int) = (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 1 * 14806124219741804380575910437829976606152514624880741050752965394821665705363817550190771762908455535244234667190117847637396597464616979733974178883359553355776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2)))) = N3.frac (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259) (7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G002082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G002082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G002082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G002082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((497030534679 : Int) * 1099511627776 - (994061069357 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (994061069357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (994061069357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (994061069357 : Int) = (1 : Int) * 1099511627776 * (994061069357 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) / q11EdgeS002G002082P02LogDown) = N3.frac (1) (994061069357) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4868822901787427557960821803469157119478022345265732611043404292828844291607636017374088500971685646838907135322063499008202803980800152 : Int) * 7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 - (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335) * (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) = (-287362855115705565730242057614567485962005015924448958367977172315034742337693632178973278631029134498342861863264146198203295363966235427019496579855566135622371 : Int) * 48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 * 7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) = N3.frac (-287362855115705565730242057614567485962005015924448958367977172315034742337693632178973278631029134498342861863264146198203295363966235427019496579855566135622371) (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G002082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-287362855115705565730242057614567485962005015924448958367977172315034742337693632178973278631029134498342861863264146198203295363966235427019496579855566135622371 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) * (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Int) = (349409494322683324188124942827138468415383085319303818344979636320763482036104865822097568586240803500271278604135155577537601249332886764438665936889512345871753916803171301517 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogK : Rat) * L2.lo)) = N3.frac (349409494322683324188124942827138468415383085319303818344979636320763482036104865822097568586240803500271278604135155577537601249332886764438665936889512345871753916803171301517) (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4868822901787427557960821803469157119478022345265732611043404292828844291607636017374088500971685646838907135322063499008202803980800152 : Int) * 7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 + (199358836724774515035840959664273424065853998852244043962169600964349638948778951462754117588379059129969379900000771575012060088663484558108259 : Int) * 48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335) * (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) = (-287362855115705412223937779538190908364466074433912427660398056087120891467100889629751288071236508177672318811388616121780772363372122667733228308972456392262941 : Int) * 48290919008344844421971011638037812818025147583884604485362959844733662845377475598512254243901074247686327019087688218333217576112136335 * 7403062109870902190287955218914988303076257312440370525376482697410832852681908775095385881454227767622117333595058923818698298732308489866987089441679776677888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) = N3.frac (-287362855115705412223937779538190908364466074433912427660398056087120891467100889629751288071236508177672318811388616121780772363372122667733228308972456392262941) (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (994061069357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-287362855115705412223937779538190908364466074433912427660398056087120891467100889629751288071236508177672318811388616121780772363372122667733228308972456392262941 : Int) * 994061069357 + (1 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) * (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) = (-287362855112838205167791911678822212039947157066642403764940437958036333014867626201510885031642268038262197761003630208559521653019424667228366386431403410851101 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 * 994061069357 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) / q11EdgeS002G002082P02LogDown)) = N3.frac (-287362855112838205167791911678822212039947157066642403764940437958036333014867626201510885031642268038262197761003630208559521653019424667228366386431403410851101) (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G002082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-287362855112838205167791911678822212039947157066642403764940437958036333014867626201510885031642268038262197761003630208559521653019424667228366386431403410851101 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880) * (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Int) = (349409494322956777001097059656089910047518436917697363075776970275343550111987386274069455687981825249472491604526187927192066357995969471951667176994954417974190941765605443443 : Int) * 2850178912300297343260862759282270496684359065289542652269945838503170648282534878411723564359877690534515173434097685670198845011938768598790029435046714020986880 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) / q11EdgeS002G002082P02LogDown)) + ((q11EdgeS002G002082P02LogK : Rat) * L2.hi)) = N3.frac (349409494322956777001097059656089910047518436917697363075776970275343550111987386274069455687981825249472491604526187927192066357995969471951667176994954417974190941765605443443) (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1413390991631 : Int) * 271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 ≤ (349409494322683324188124942827138468415383085319303818344979636320763482036104865822097568586240803500271278604135155577537601249332886764438665936889512345871753916803171301517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 226392678584642856514985057786672653115958732774137083192885292827205090048301276752306436318206221627080183590995472730518561554066075388545068179670680276358555929925168136192 rfl
  have hInt115 : (349409494322683324188124942827138468415383085319303818344979636320763482036104865822097568586240803500271278604135155577537601249332886764438665936889512345871753916803171301517 : Int) * 1099511627776 < ((1413390991631 : Int)+1) * 271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45421563997706667340306571936139093165127146102505396920139021910417232824102333325715906779468881611456190828607654336112645436360824387798280269563968811641444070074831863807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogK : Rat) * L2.lo))) = N3.frac (1413390991631) 1099511627776 := root129_rdn_cert (1413390991631 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1413390991633 : Int)-1) * 271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 < (349409494322956777001097059656089910047518436917697363075776970275343550111987386274069455687981825249472491604526187927192066357995969471951667176994954417974190941765605443443 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 255242983513191595760536380274855533538642647507138977841266878728065117069118482900053840278175652202180712453047268436630141459376473803642946303860923121335264570179235872767 rfl
  have hInt119 : (349409494322956777001097059656089910047518436917697363075776970275343550111987386274069455687981825249472491604526187927192066357995969471951667176994954417974190941765605443443 : Int) * 1099511627776 ≤ (1413390991633 : Int) * 271814242582349523855291629722811746281085878876642480113024314737622322872403610078022343097675103238536374419603127066631206990426899776343348449234649088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16571259069157928094755249447956212742443231369503502271757436009557205803285127177968502819499451036355661966555858630001065531050425972700402145373725966664735429820764127232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) / q11EdgeS002G002082P02LogDown)) + ((q11EdgeS002G002082P02LogK : Rat) * L2.hi))) = N3.frac (1413390991633) 1099511627776 := root129_rup_cert (1413390991633 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G002082P02LogPositive.lo = N3.frac (1413390991631) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G002082P02LogPositive.hi = N3.frac (1413390991633) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1413390991631 : Int) * 1099511627776 = (1413390991631 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogK : Rat) * L2.lo))) = q11EdgeS002G002082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1413390991633 : Int) * 1099511627776 = (1413390991633 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G002082P02LogY * q11EdgeS002G002082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G002082P02LogY) * q11EdgeS002G002082P02LogP6) / ((1 : Rat) - (q11EdgeS002G002082P02LogY ^ 2))))) + ((q11EdgeS002G002082P02LogUp - q11EdgeS002G002082P02LogDown) / q11EdgeS002G002082P02LogDown)) + ((q11EdgeS002G002082P02LogK : Rat) * L2.hi))) = q11EdgeS002G002082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G002082P02LogValue : QI := ⟨((1413390991631 : Rat) / 1099511627776), ((1413390991633 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G002082P02LogValue_exact : logI q11EdgeS002G002082P02LogArgument = q11EdgeS002G002082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G002082P02LogArgument q11EdgeS002G002082P02LogK q11EdgeS002G002082P02LogPositive q11EdgeS002G002082P02LogValue q11EdgeS002G002082P02LogK_exact q11EdgeS002G002082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02LogArgument = N3.frac (145818734452750298065643638912489928621561) (40321816994100708375080764285314025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40321816994100708375080764285314025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40321816994100708375080764285314024999999 rfl
  have hInt7 : (0 : Int) * 40321816994100708375080764285314025000000 < (145818734452750298065643638912489928621561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145818734452750298065643638912489928621560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G002082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P02LogPositive.lo = N3.frac (1413390991631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G002082P02LogPositive.hi = N3.frac (1413390991633) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G002082P02LogValue.lo = N3.frac (1413390991631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G002082P02LogValue.hi = N3.frac (1413390991633) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1413390991631 : Int) * 1099511627776 = (1413390991631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G002082P02LogPositive.lo = q11EdgeS002G002082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1413390991633 : Int) * 1099511627776 = (1413390991633 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G002082P02LogPositive.hi = q11EdgeS002G002082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G002082P02AtanMagnitude : Rat := ((380757934432321823669 : Rat) / 29019473110000000000)
def q11EdgeS002G002082P02AtanReduced : Rat := ((29019473110000000000 : Rat) / 380757934432321823669)
def q11EdgeS002G002082P02AtanRatio : Rat := ((29019473110000000000 : Rat) / 380757934432321823669)
def q11EdgeS002G002082P02AtanDown : Rat := ((83799299321 : Rat) / 1099511627776)
def q11EdgeS002G002082P02AtanUp : Rat := ((41899649661 : Rat) / 549755813888)
def q11EdgeS002G002082P02AtanIndex : Nat := 0
theorem q11EdgeS002G002082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G002082P02AtanArgument = q11EdgeS002G002082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G002082P02AtanArgument = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (0 : Int) * 29019473110000000000 ≤ (380757934432321823669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380757934432321823669 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G002082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G002082P02AtanMagnitude = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380757934432321823669 : Int) * 29019473110000000000 = (380757934432321823669 : Int) * 29019473110000000000 := rfl
  have hBridge11 : q11EdgeS002G002082P02AtanArgument = q11EdgeS002G002082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G002082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G002082P02AtanMagnitude = q11EdgeS002G002082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G002082P02AtanMagnitude = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt5 : (1 : Int) * 29019473110000000000 < (380757934432321823669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351738461322321823668 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29019473110000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29019473110000000000 * (380757934432321823669 : Int) = (29019473110000000000 : Int) * 1 * (380757934432321823669 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G002082P02AtanMagnitude) = N3.frac (29019473110000000000) (380757934432321823669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G002082P02AtanReduced = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hInt14 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29019473110000000000 : Int) * 380757934432321823669 = (29019473110000000000 : Int) * 380757934432321823669 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G002082P02AtanMagnitude) = q11EdgeS002G002082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G002082P02AtanIndex_exact : atIdx q11EdgeS002G002082P02AtanReduced = q11EdgeS002G002082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G002082P02AtanReduced = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380757934432321823669 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380757934432321823668 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29019473110000000000 : Int) * 8 < (1 : Int) * 380757934432321823669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148602149552321823668 rfl
  have hBridge13 : q11EdgeS002G002082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G002082P02AtanIndex]
theorem q11EdgeS002G002082P02AtanRatio_exact : (q11EdgeS002G002082P02AtanReduced - (q11EdgeS002G002082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G002082P02AtanReduced * ((q11EdgeS002G002082P02AtanIndex : Rat) / 4)) = q11EdgeS002G002082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G002082P02AtanReduced = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G002082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G002082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G002082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29019473110000000000 : Int) * 1 - (0 : Int) * 380757934432321823669) * (380757934432321823669 : Int) = (29019473110000000000 : Int) * 380757934432321823669 * 1 := rfl
  have hBridge16 : (q11EdgeS002G002082P02AtanReduced - ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (29019473110000000000) (380757934432321823669) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29019473110000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380757934432321823669 * 1 := rfl
  have hBridge22 : (q11EdgeS002G002082P02AtanReduced * ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G002082P02AtanReduced * ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29019473110000000000 : Int) * 1 * (380757934432321823669 : Int) = (29019473110000000000 : Int) * 380757934432321823669 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P02AtanReduced - ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P02AtanReduced * ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29019473110000000000) (380757934432321823669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G002082P02AtanRatio = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hInt35 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380757934432321823669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29019473110000000000 : Int) * 380757934432321823669 = (29019473110000000000 : Int) * 380757934432321823669 := rfl
  have hBridge38 : ((q11EdgeS002G002082P02AtanReduced - ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G002082P02AtanReduced * ((q11EdgeS002G002082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G002082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G002082P02AtanDown_exact : rdn q11EdgeS002G002082P02AtanRatio = q11EdgeS002G002082P02AtanDown := by
  have hBridge1 : q11EdgeS002G002082P02AtanRatio = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hInt2 : 0 < (380757934432321823669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (83799299321 : Int) * 380757934432321823669 ≤ (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38132384720886571251 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 < ((83799299321 : Int)+1) * 380757934432321823669 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342625549711435252417 rfl
  have hBridge5 : (rdn q11EdgeS002G002082P02AtanRatio) = N3.frac (83799299321) 1099511627776 := root129_rdn_cert (83799299321 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83799299321 : Int) * 1099511627776 = (83799299321 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G002082P02AtanRatio) = q11EdgeS002G002082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G002082P02AtanUp_exact : rup q11EdgeS002G002082P02AtanRatio = q11EdgeS002G002082P02AtanUp := by
  have hBridge1 : q11EdgeS002G002082P02AtanRatio = N3.frac (29019473110000000000) (380757934432321823669) := rfl
  have hInt2 : 0 < (380757934432321823669 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((83799299322 : Int)-1) * 380757934432321823669 < (29019473110000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38132384720886571250 rfl
  have hInt4 : (29019473110000000000 : Int) * 1099511627776 ≤ (83799299322 : Int) * 380757934432321823669 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342625549711435252418 rfl
  have hBridge5 : (rup q11EdgeS002G002082P02AtanRatio) = N3.frac (83799299322) 1099511627776 := root129_rup_cert (83799299322 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G002082P02AtanUp = N3.frac (41899649661) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (83799299322 : Int) * 549755813888 = (41899649661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G002082P02AtanRatio) = q11EdgeS002G002082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G002082P02AtanH0 : Rat := ((8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G002082P02AtanH1 : Rat := ((2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G002082P02AtanH2 : Rat := ((1219367606598393963185619368123183198486751431112127152514902237372234566293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G002082P02AtanH3 : Rat := ((144038079851686749510285798162234171467835917916895 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G002082P02AtanH4 : Rat := ((13234983112660705962218567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G002082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G002082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G002082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G002082P02AtanP1 : Rat := ((7022322566690551061041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G002082P02AtanP2 : Rat := ((49313014230651368954323776270316850908003681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G002082P02AtanP3 : Rat := ((346291892663435391386845912509348788469453038125149192193683691921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G002082P02AtanP4 : Rat := ((2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G002082P02AtanP5 : Rat := ((17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G002082P02AtanP6 : Rat := ((119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G002082P02AtanH6_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 6 0 = q11EdgeS002G002082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G002082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G002082P02AtanH5_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 5 1 = q11EdgeS002G002082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7022322566690551061041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH6)) = q11EdgeS002G002082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 5 0 q11EdgeS002G002082P02AtanH6 q11EdgeS002G002082P02AtanH5 q11EdgeS002G002082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adc8c30702992fb5 : q11EdgeS002G002082P02AtanH4 = N3.frac (13234983112660705962218567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanH4_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 4 2 = q11EdgeS002G002082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH4 = N3.frac (13234983112660705962218567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adc8c30702992fb5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7022322566690551061041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7022322566690551061041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH5) = N3.frac (-7022322566690551061041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7022322566690551061041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234983112660705962218567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH5)) = N3.frac (13234983112660705962218567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234983112660705962218567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234983112660705962218567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH5)) = q11EdgeS002G002082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 4 1 q11EdgeS002G002082P02AtanH5 q11EdgeS002G002082P02AtanH4 q11EdgeS002G002082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6a1ae3f4deb8cfe0 : q11EdgeS002G002082P02AtanH3 = N3.frac (144038079851686749510285798162234171467835917916895) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanH3_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 3 3 = q11EdgeS002G002082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH3 = N3.frac (144038079851686749510285798162234171467835917916895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a1ae3f4deb8cfe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH4 = N3.frac (13234983112660705962218567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_adc8c30702992fb5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7022322566690551061041 : Int) * (13234983112660705962218567 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-92940320581805627411285753811121068300200548247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH4) = N3.frac (-92940320581805627411285753811121068300200548247) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-92940320581805627411285753811121068300200548247 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144038079851686749510285798162234171467835917916895 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH4)) = N3.frac (144038079851686749510285798162234171467835917916895) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144038079851686749510285798162234171467835917916895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144038079851686749510285798162234171467835917916895 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH4)) = q11EdgeS002G002082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 3 2 q11EdgeS002G002082P02AtanH4 q11EdgeS002G002082P02AtanH3 q11EdgeS002G002082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e99d1d228ac742ab : q11EdgeS002G002082P02AtanH2 = N3.frac (1219367606598393963185619368123183198486751431112127152514902237372234566293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanH2_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 2 4 = q11EdgeS002G002082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH2 = N3.frac (1219367606598393963185619368123183198486751431112127152514902237372234566293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e99d1d228ac742ab
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH3 = N3.frac (144038079851686749510285798162234171467835917916895) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6a1ae3f4deb8cfe0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7022322566690551061041 : Int) * (144038079851686749510285798162234171467835917916895 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1011481858605275443121159978331866596338981884535357092674172024710187695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH3) = N3.frac (-1011481858605275443121159978331866596338981884535357092674172024710187695) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1011481858605275443121159978331866596338981884535357092674172024710187695 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219367606598393963185619368123183198486751431112127152514902237372234566293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH3)) = N3.frac (1219367606598393963185619368123183198486751431112127152514902237372234566293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219367606598393963185619368123183198486751431112127152514902237372234566293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219367606598393963185619368123183198486751431112127152514902237372234566293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH3)) = q11EdgeS002G002082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 2 3 q11EdgeS002G002082P02AtanH3 q11EdgeS002G002082P02AtanH2 q11EdgeS002G002082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_ad9d9631ce124dec : q11EdgeS002G002082P02AtanH1 = N3.frac (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanH1_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 1 5 = q11EdgeS002G002082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH1 = N3.frac (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad9d9631ce124dec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH2 = N3.frac (1219367606598393963185619368123183198486751431112127152514902237372234566293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e99d1d228ac742ab
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7022322566690551061041 : Int) * (1219367606598393963185619368123183198486751431112127152514902237372234566293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8562792660907348021572093759502448989575795757236935285702426256594603108306338291264767604091013 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH2) = N3.frac (-8562792660907348021572093759502448989575795757236935285702426256594603108306338291264767604091013) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8562792660907348021572093759502448989575795757236935285702426256594603108306338291264767604091013 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH2)) = N3.frac (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH2)) = q11EdgeS002G002082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 1 4 q11EdgeS002G002082P02AtanH2 q11EdgeS002G002082P02AtanH1 q11EdgeS002G002082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1266fcb3a5413cb1 : q11EdgeS002G002082P02AtanH0 = N3.frac (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanH0_exact : hsum (-q11EdgeS002G002082P02AtanDown ^ 2) 0 6 = q11EdgeS002G002082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge8 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (-7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G002082P02AtanH0 = N3.frac (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1266fcb3a5413cb1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G002082P02AtanH1 = N3.frac (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ad9d9631ce124dec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7022322566690551061041 : Int) * (2458502233827743797144677976866330243376547927564697014003130630778069180168333496985256442807654267 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-17264395716867695149697015685693020476782714148709688200262593357352195633784731278251802978956989767994596109153141111947 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH1) = N3.frac (-17264395716867695149697015685693020476782714148709688200262593357352195633784731278251802978956989767994596109153141111947) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-17264395716867695149697015685693020476782714148709688200262593357352195633784731278251802978956989767994596109153141111947 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH1)) = N3.frac (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G002082P02AtanDown ^ 2)) * q11EdgeS002G002082P02AtanH1)) = q11EdgeS002G002082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G002082P02AtanDown ^ 2) 0 5 q11EdgeS002G002082P02AtanH1 q11EdgeS002G002082P02AtanH0 q11EdgeS002G002082P02AtanH1_exact hBridge33
theorem q11EdgeS002G002082P02AtanP0_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G002082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G002082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23b6d25535c5c8b5 : q11EdgeS002G002082P02AtanP1 = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP1_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G002082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP1 = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23b6d25535c5c8b5
  have hBridge2 : q11EdgeS002G002082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP0 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7022322566690551061041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7022322566690551061041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP0 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 0 q11EdgeS002G002082P02AtanP0 q11EdgeS002G002082P02AtanP1 q11EdgeS002G002082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4924cf880f7e1e64 : q11EdgeS002G002082P02AtanP2 = N3.frac (49313014230651368954323776270316850908003681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP2_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G002082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP2 = N3.frac (49313014230651368954323776270316850908003681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4924cf880f7e1e64
  have hBridge2 : q11EdgeS002G002082P02AtanP1 = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23b6d25535c5c8b5
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7022322566690551061041 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49313014230651368954323776270316850908003681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP1 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (49313014230651368954323776270316850908003681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49313014230651368954323776270316850908003681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49313014230651368954323776270316850908003681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP1 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 1 q11EdgeS002G002082P02AtanP1 q11EdgeS002G002082P02AtanP2 q11EdgeS002G002082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1492d1fd4fe7b674 : q11EdgeS002G002082P02AtanP3 = N3.frac (346291892663435391386845912509348788469453038125149192193683691921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP3_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G002082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP3 = N3.frac (346291892663435391386845912509348788469453038125149192193683691921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1492d1fd4fe7b674
  have hBridge2 : q11EdgeS002G002082P02AtanP2 = N3.frac (49313014230651368954323776270316850908003681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4924cf880f7e1e64
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49313014230651368954323776270316850908003681 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (346291892663435391386845912509348788469453038125149192193683691921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP2 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (346291892663435391386845912509348788469453038125149192193683691921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (346291892663435391386845912509348788469453038125149192193683691921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (346291892663435391386845912509348788469453038125149192193683691921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP2 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 2 q11EdgeS002G002082P02AtanP2 q11EdgeS002G002082P02AtanP3 q11EdgeS002G002082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6050322bbbee4c33 : q11EdgeS002G002082P02AtanP4 = N3.frac (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP4_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G002082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP4 = N3.frac (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6050322bbbee4c33
  have hBridge2 : q11EdgeS002G002082P02AtanP3 = N3.frac (346291892663435391386845912509348788469453038125149192193683691921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1492d1fd4fe7b674
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (346291892663435391386845912509348788469453038125149192193683691921 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP3 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP3 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 3 q11EdgeS002G002082P02AtanP3 q11EdgeS002G002082P02AtanP4 q11EdgeS002G002082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e37d076d2b66d060 : q11EdgeS002G002082P02AtanP5 = N3.frac (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP5_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G002082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP5 = N3.frac (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e37d076d2b66d060
  have hBridge2 : q11EdgeS002G002082P02AtanP4 = N3.frac (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6050322bbbee4c33
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2431773372512424425927521480005599240607505332013022166352618832458802497120384709549761 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP4 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP4 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 4 q11EdgeS002G002082P02AtanP4 q11EdgeS002G002082P02AtanP5 q11EdgeS002G002082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df59f344e42538df : q11EdgeS002G002082P02AtanP6 = N3.frac (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanP6_exact : (q11EdgeS002G002082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G002082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G002082P02AtanP6 = N3.frac (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df59f344e42538df
  have hBridge2 : q11EdgeS002G002082P02AtanP5 = N3.frac (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e37d076d2b66d060
  have hBridge3 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (83799299321 : Int) * (83799299321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7022322566690551061041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G002082P02AtanDown ^ 2) = (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanDown) := pow_two q11EdgeS002G002082P02AtanDown
  have hBridge10 : (q11EdgeS002G002082P02AtanDown ^ 2) = N3.frac (7022322566690551061041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17076697030871185844160135200772612622251733464182904425085858581775875384569092239779384378496426063937961201 : Int) * (7022322566690551061041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G002082P02AtanP5 * (q11EdgeS002G002082P02AtanDown ^ 2)) = N3.frac (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G002082P02AtanP5 * (q11EdgeS002G002082P02AtanDown ^ 2)) = q11EdgeS002G002082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G002082P02AtanDown ^ 2) 5 q11EdgeS002G002082P02AtanP5 q11EdgeS002G002082P02AtanP6 q11EdgeS002G002082P02AtanP5_exact hBridge19
def q11EdgeS002G002082P02AtanSeries : QI := ⟨((11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Rat) / (45045 * 2 ^ 520)), ((11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G002082P02AtanShifted : QI := ⟨((11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Rat) / (45045 * 2 ^ 520)), ((11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G002082P02AtanPositive : QI := ⟨((4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G002082P02AtanValue : QI := ⟨((1643471219501 : Rat) / 1099511627776), ((1643471219503 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_080e7f224f7b9c78 : q11EdgeS002G002082P02AtanSeries.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3f0dd36212ecfb1a : q11EdgeS002G002082P02AtanSeries.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanSeries_exact : atser q11EdgeS002G002082P02AtanRatio = q11EdgeS002G002082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G002082P02AtanRatio q11EdgeS002G002082P02AtanDown q11EdgeS002G002082P02AtanUp q11EdgeS002G002082P02AtanH0 q11EdgeS002G002082P02AtanP6 q11EdgeS002G002082P02AtanSeries
    q11EdgeS002G002082P02AtanDown_exact q11EdgeS002G002082P02AtanUp_exact q11EdgeS002G002082P02AtanH0_exact q11EdgeS002G002082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02AtanDown = N3.frac (83799299321) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G002082P02AtanUp = N3.frac (41899649661) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G002082P02AtanH0 = N3.frac (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1266fcb3a5413cb1
  have hBridge7 : q11EdgeS002G002082P02AtanP6 = N3.frac (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_df59f344e42538df
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (83799299321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83799299321 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G002082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (83799299321 : Int) * (8930231431854270568008062915304743124075647858004549783757972077055991814654570008113469346136720596157409894776416923435893 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (748347136763758433380628350981022040985431856299915773108980126305175134552764266330450016268669204226740354204456076138894337261928653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) = N3.frac (748347136763758433380628350981022040985431856299915773108980126305175134552764266330450016268669204226740354204456076138894337261928653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (83799299321 : Int) * (119918074924424258246369268455275138888422322847418566365994712427125619808633270834409034347457190969470591128493528180148840670241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) = N3.frac (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat)) = N3.frac (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((748347136763758433380628350981022040985431856299915773108980126305175134552764266330450016268669204226740354204456076138894337261928653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) - ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat))) = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((748347136763758433380628350981022040985431856299915773108980126305175134552764266330450016268669204226740354204456076138894337261928653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10049050654589932870380900888779404665120749453748925455076694142584018214011306202571902095429135061284524238883436339779641109656663816206361 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11761050283689074356484250704436161269842123232353598989590972228703308100011312654799706197647460774659052754145237565276370459055632650479612654297953711032929 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) + ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat))) = N3.frac (11761050283689074356484250704436161269842123232353598989590972228703308100011312654799706197647460774659052754145237565276370459055632650479612654297953711032929) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41899649661 : Int) * 1099511627776 - (83799299321 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G002082P02AtanUp - q11EdgeS002G002082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11761050283689074356484250704436161269842123232353598989590972228703308100011312654799706197647460774659052754145237565276370459055632650479612654297953711032929 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) + ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P02AtanUp - q11EdgeS002G002082P02AtanDown)) = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G002082P02AtanSeries.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_080e7f224f7b9c78
  have hBridge52 : q11EdgeS002G002082P02AtanSeries.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0dd36212ecfb1a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) - ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat))) = q11EdgeS002G002082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanH0) + ((q11EdgeS002G002082P02AtanDown * q11EdgeS002G002082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G002082P02AtanUp - q11EdgeS002G002082P02AtanDown)) = q11EdgeS002G002082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d06b0bf5ffe1d742 : q11EdgeS002G002082P02AtanShifted.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_967c607cbafd2f30 : q11EdgeS002G002082P02AtanShifted.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanShifted_exact : atanS q11EdgeS002G002082P02AtanReduced = q11EdgeS002G002082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G002082P02AtanReduced q11EdgeS002G002082P02AtanRatio q11EdgeS002G002082P02AtanIndex q11EdgeS002G002082P02AtanSeries q11EdgeS002G002082P02AtanShifted
    q11EdgeS002G002082P02AtanIndex_exact q11EdgeS002G002082P02AtanRatio_exact q11EdgeS002G002082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02AtanSeries.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_080e7f224f7b9c78
  have hBridge5 : q11EdgeS002G002082P02AtanSeries.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3f0dd36212ecfb1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G002082P02AtanSeries.lo) = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G002082P02AtanSeries.hi) = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G002082P02AtanShifted.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d06b0bf5ffe1d742
  have hBridge17 : q11EdgeS002G002082P02AtanShifted.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967c607cbafd2f30
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G002082P02AtanSeries.lo) = q11EdgeS002G002082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G002082P02AtanSeries.hi) = q11EdgeS002G002082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G002082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_af8a9de46bda1802 : q11EdgeS002G002082P02AtanPositive.lo = N3.frac (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_073fc80c3a5093c4 : q11EdgeS002G002082P02AtanPositive.hi = N3.frac (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G002082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G002082P02AtanPositive_exact : atanP q11EdgeS002G002082P02AtanMagnitude = q11EdgeS002G002082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G002082P02AtanMagnitude q11EdgeS002G002082P02AtanReduced q11EdgeS002G002082P02AtanShifted q11EdgeS002G002082P02AtanPositive
    q11EdgeS002G002082P02AtanReduced_exact q11EdgeS002G002082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02AtanMagnitude = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (1 : Int) * 29019473110000000000 < (380757934432321823669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 351738461322321823668 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G002082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G002082P02AtanShifted.lo = N3.frac (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d06b0bf5ffe1d742
  have hBridge24 : q11EdgeS002G002082P02AtanShifted.hi = N3.frac (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_967c607cbafd2f30
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11761050283829693519933234574498745317058156408596044592927315854193758825257637524774842540005779963071547749986131969388734220383958104544086195109575552010849 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P02AtanShifted.hi) = N3.frac (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (11761050283689004716563214396201369530198963991079269702797257748649904418520904547553483099295476951377531430239262863523394996841797977566722733617707400951199 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P02AtanShifted.lo) = N3.frac (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G002082P02AtanPositive.lo = N3.frac (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af8a9de46bda1802
  have hBridge46 : q11EdgeS002G002082P02AtanPositive.hi = N3.frac (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_073fc80c3a5093c4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G002082P02AtanShifted.hi) = q11EdgeS002G002082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G002082P02AtanShifted.lo) = q11EdgeS002G002082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G002082P02AtanValue_exact : atanI q11EdgeS002G002082P02AtanArgument = q11EdgeS002G002082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G002082P02AtanArgument q11EdgeS002G002082P02AtanMagnitude q11EdgeS002G002082P02AtanPositive q11EdgeS002G002082P02AtanValue
    q11EdgeS002G002082P02AtanMagnitude_exact q11EdgeS002G002082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02AtanArgument = N3.frac (380757934432321823669) (29019473110000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29019473110000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29019473109999999999 rfl
  have hInt7 : (0 : Int) * 29019473110000000000 ≤ (380757934432321823669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380757934432321823669 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G002082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G002082P02AtanPositive.lo = N3.frac (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af8a9de46bda1802
  have hBridge10 : q11EdgeS002G002082P02AtanPositive.hi = N3.frac (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_073fc80c3a5093c4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1643471219501 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1683606994243376652168505282059073446633457247194057902590117521780754123816057579892675255127021492653225816818885221001621457459288679624822127816226781120112748749737951232 rfl
  have hInt13 : (4407950363899083075876238268753569320806011448181510803808404475317705215938685220262191264384227577813213131809027025105557839926053663486326336916978948301146305693255374307 : Int) * 1099511627776 < ((1643471219501 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1265390604410257558526377315812910629598515572086139166255379671737052813364913726601662771049385562524007996911633646970582368962899470976921542689042057279887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G002082P02AtanPositive.lo) = N3.frac (1643471219501) 1099511627776 := root129_rdn_cert (1643471219501 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1643471219503 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1685067465452473761056467430916436904500083598397017530832460675272360334556388117151044734233606583817833486950900179887255474811411216526600482980740196025878453218101428223 rfl
  have hInt17 : (4407950363901766501858581603043097863770710081780855596819303301693308746577421315567040725414246795378056654210471596732940499922252952142619612013213961149256380552129374749 : Int) * 1099511627776 ≤ (1643471219503 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1263930133201160449638415166955547171731889220883179538013036518245446602624583189343293291942800471359400326779618688084948351610776934075143187524528642374121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G002082P02AtanPositive.hi) = N3.frac (1643471219503) 1099511627776 := root129_rup_cert (1643471219503 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G002082P02AtanValue.lo = N3.frac (1643471219501) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G002082P02AtanValue.hi = N3.frac (1643471219503) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1643471219501 : Int) * 1099511627776 = (1643471219501 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G002082P02AtanPositive.lo) = q11EdgeS002G002082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1643471219503 : Int) * 1099511627776 = (1643471219503 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G002082P02AtanPositive.hi) = q11EdgeS002G002082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G002082P02 : EV := ⟨⟨((-253669579871 : Rat) / 549755813888), ((-253669579869 : Rat) / 549755813888)⟩, ⟨((1413390991631 : Rat) / 2199023255552), ((1413390991633 : Rat) / 2199023255552)⟩, ⟨((1643471219501 : Rat) / 1099511627776), ((1643471219503 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G002082P02AtU_exact : edge q11EdgeS002G002082P02U q11EdgeS002G002082Y = q11EdgeS002G002082P02 := by
  refine q11Edge082_exact q11EdgeS002G002082P02U q11EdgeS002G002082Y q11EdgeS002G002082P02LogArgument q11EdgeS002G002082P02AtanArgument q11EdgeS002G002082P02LogValue q11EdgeS002G002082P02AtanValue q11EdgeS002G002082P02
    q11EdgeS002G002082P02LogArgument_exact q11EdgeS002G002082P02AtanArgument_exact q11EdgeS002G002082P02LogValue_exact q11EdgeS002G002082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G002082P02U = N3.frac (380757934432321823669) (200802930740815405000) := rfl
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
  have hInt18 : (0 : Int) * 200802930740815405000 ≤ (380757934432321823669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380757934432321823669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G002082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40160586148163081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40160586148163080 rfl
  have hInt22 : (0 : Int) * 40160586148163081 ≤ (5803894622000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5803894622000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G002082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G002082P02LogValue.lo = N3.frac (1413390991631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G002082P02LogValue.hi = N3.frac (1413390991633) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1413390991631 : Int) * (2199023255552 : Int) = (1413390991631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) = N3.frac (1413390991631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1413390991633 : Int) * (2199023255552 : Int) = (1413390991633 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) = N3.frac (1413390991633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G002082P02AtanValue.lo = N3.frac (1643471219501) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G002082P02AtanValue.hi = N3.frac (1643471219503) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1413390991631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785632263921 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) - (1 : Rat)) = N3.frac (-785632263921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380757934432321823669 : Int) * (-785632263921 : Int) * (441570314482050671026173378560000 : Int) = (-299135718033948672285531832546149 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) - (1 : Rat))) = N3.frac (-299135718033948672285531832546149) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5803894622000000 : Int) * (1643471219501 : Int) * (344976808189102086739197952 : Int) = (74519795095887776747046875 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.lo) = N3.frac (74519795095887776747046875) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-299135718033948672285531832546149 : Int) * 344976808189102086739197952 + (74519795095887776747046875 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (-203750380311212318049311832546149 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge57 : ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.lo)) = N3.frac (-203750380311212318049311832546149) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1413390991633 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-785632263919 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) - (1 : Rat)) = N3.frac (-785632263919) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200802930740815405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380757934432321823669 : Int) * (-785632263919 : Int) * (441570314482050671026173378560000 : Int) = (-299135718033187156416667188898811 : Int) * 200802930740815405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) - (1 : Rat))) = N3.frac (-299135718033187156416667188898811) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40160586148163081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5803894622000000 : Int) * (1643471219503 : Int) * (344976808189102086739197952 : Int) = (74519795095978462600515625 : Int) * 40160586148163081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.hi) = N3.frac (74519795095978462600515625) (344976808189102086739197952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344976808189102086739197952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441570314482050671026173378560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-299135718033187156416667188898811 : Int) * 344976808189102086739197952 + (74519795095978462600515625 : Int) * 441570314482050671026173378560000) * (441570314482050671026173378560000 : Int) = (-203750380310334724288007188898811 : Int) * 441570314482050671026173378560000 * 344976808189102086739197952 := rfl
  have hBridge77 : ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.hi)) = N3.frac (-203750380310334724288007188898811) (441570314482050671026173378560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-507339159742 : Int) * 441570314482050671026173378560000 ≤ (-203750380311212318049311832546149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374164097144988728805856301285376 rfl
  have hInt80 : (-203750380311212318049311832546149 : Int) * 1099511627776 < ((-507339159742 : Int)+1) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67406217337061942220317077274623 rfl
  have hBridge81 : (rdn ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.lo))) = N3.frac (-507339159742) 1099511627776 := root129_rdn_cert (-507339159742 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441570314482050671026173378560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-507339159738 : Int)-1) * 441570314482050671026173378560000 < (-203750380310334724288007188898811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14377698716967853839558234865663 rfl
  have hInt84 : (-203750380310334724288007188898811 : Int) * 1099511627776 ≤ (-507339159738 : Int) * 441570314482050671026173378560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 427192615765082817186615143694336 rfl
  have hBridge85 : (rup ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.hi))) = N3.frac (-507339159738) 1099511627776 := root129_rup_cert (-507339159738 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G002082P02.g.lo = N3.frac (-253669579871) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-507339159742 : Int) * 549755813888 = (-253669579871 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.lo))) = q11EdgeS002G002082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G002082P02.g.hi = N3.frac (-253669579869) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-507339159738 : Int) * 549755813888 = (-253669579869 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G002082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G002082Y * q11EdgeS002G002082P02AtanValue.hi))) = q11EdgeS002G002082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G002082P02.l.lo = N3.frac (1413390991631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1413390991631 : Int) * 2199023255552 = (1413390991631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.lo) = q11EdgeS002G002082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G002082P02.l.hi = N3.frac (1413390991633) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1413390991633 : Int) * 2199023255552 = (1413390991633 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G002082P02LogValue.hi) = q11EdgeS002G002082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G002082P02.a.lo = N3.frac (1643471219501) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1643471219501 : Int) * 1099511627776 = (1643471219501 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G002082P02AtanValue.lo = q11EdgeS002G002082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G002082P02.a.hi = N3.frac (1643471219503) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1643471219503 : Int) * 1099511627776 = (1643471219503 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G002082P02AtanValue.hi = q11EdgeS002G002082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G002082P02_exact : edge (q11EdgeS002G002082X - pinnedEdge 2) q11EdgeS002G002082Y = q11EdgeS002G002082P02 := by
  rw [q11EdgeS002G002082P02U_exact]
  exact q11EdgeS002G002082P02AtU_exact

end Li2Lean.P0.Q11Data
end
