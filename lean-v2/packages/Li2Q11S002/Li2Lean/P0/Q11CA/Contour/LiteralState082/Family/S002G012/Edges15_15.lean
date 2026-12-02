/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G012.Coordinates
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
def q11EdgeS002G012082E2U : Rat := ((494425894498868332001 : Rat) / 1256312950191206245000)
def q11EdgeS002G012082E2LogArgument : Rat := ((285839142773136915080261080461459960664001 : Rat) / 1578322228818132263465305328127000025000000)
def q11EdgeS002G012082E2AtanArgument : Rat := ((494425894498868332001 : Rat) / 203426098675000000000)
theorem q11EdgeS002G012082E2U_exact : q11EdgeS002G012082X - 2 = q11EdgeS002G012082E2U := by
  have hBridge1 : q11EdgeS002G012082X = N3.frac (3007051794881280822001) (1256312950191206245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007051794881280822001 : Int) * 1 - (2 : Int) * 1256312950191206245000) * (1256312950191206245000 : Int) = (494425894498868332001 : Int) * 1256312950191206245000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082X - (2 : Rat)) = N3.frac (494425894498868332001) (1256312950191206245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G012082E2U = N3.frac (494425894498868332001) (1256312950191206245000) := rfl
  have hInt9 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (494425894498868332001 : Int) * 1256312950191206245000 = (494425894498868332001 : Int) * 1256312950191206245000 := rfl
  have hBridge12 : (q11EdgeS002G012082X - (2 : Rat)) = q11EdgeS002G012082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G012082E2LogArgument_exact : q11EdgeS002G012082E2U ^ 2 + q11EdgeS002G012082Y ^ 2 = q11EdgeS002G012082E2LogArgument := by
  have hBridge1 : q11EdgeS002G012082E2U = N3.frac (494425894498868332001) (1256312950191206245000) := rfl
  have hInt2 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (494425894498868332001 : Int) * (494425894498868332001 : Int) * (1578322228818132263465305328127000025000000 : Int) = (244456965151006078324636080461459960664001 : Int) * 1256312950191206245000 * 1256312950191206245000 := rfl
  have hBridge6 : (q11EdgeS002G012082E2U * q11EdgeS002G012082E2U) = N3.frac (244456965151006078324636080461459960664001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2U ^ 2) = (q11EdgeS002G012082E2U * q11EdgeS002G012082E2U) := pow_two q11EdgeS002G012082E2U
  have hBridge8 : (q11EdgeS002G012082E2U ^ 2) = N3.frac (244456965151006078324636080461459960664001) (1578322228818132263465305328127000025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt10 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40685219735000000 : Int) * (40685219735000000 : Int) * (63132889152725290538612213125080001 : Int) = (1655287104885233470225000000000000 : Int) * 251262590038241249 * 251262590038241249 := rfl
  have hBridge14 : (q11EdgeS002G012082Y * q11EdgeS002G012082Y) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G012082Y ^ 2) = (q11EdgeS002G012082Y * q11EdgeS002G012082Y) := pow_two q11EdgeS002G012082Y
  have hBridge16 : (q11EdgeS002G012082Y ^ 2) = N3.frac (1655287104885233470225000000000000) (63132889152725290538612213125080001) := hBridge15.trans hBridge14
  have hInt17 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63132889152725290538612213125080001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((244456965151006078324636080461459960664001 : Int) * 63132889152725290538612213125080001 + (1655287104885233470225000000000000 : Int) * 1578322228818132263465305328127000025000000) * (1578322228818132263465305328127000025000000 : Int) = (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 * 63132889152725290538612213125080001 := rfl
  have hBridge21 : ((q11EdgeS002G012082E2U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G012082E2LogArgument = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := rfl
  have hInt23 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 = (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 := rfl
  have hBridge26 : ((q11EdgeS002G012082E2U ^ 2) + (q11EdgeS002G012082Y ^ 2)) = q11EdgeS002G012082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G012082E2AtanArgument_exact : q11EdgeS002G012082E2U / q11EdgeS002G012082Y = q11EdgeS002G012082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G012082E2U = N3.frac (494425894498868332001) (1256312950191206245000) := rfl
  have hBridge2 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
  have hInt3 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (40685219735000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (494425894498868332001 : Int) * 251262590038241249 * (203426098675000000000 : Int) = (494425894498868332001 : Int) * 1256312950191206245000 * (40685219735000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G012082E2U / q11EdgeS002G012082Y) = N3.frac (494425894498868332001) (203426098675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G012082E2AtanArgument = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hInt10 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (494425894498868332001 : Int) * 203426098675000000000 = (494425894498868332001 : Int) * 203426098675000000000 := rfl
  have hBridge13 : (q11EdgeS002G012082E2U / q11EdgeS002G012082Y) = q11EdgeS002G012082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G012082E2LogK : Int := -2
def q11EdgeS002G012082E2LogDown : Rat := ((796500119973 : Rat) / 1099511627776)
def q11EdgeS002G012082E2LogUp : Rat := ((398250059987 : Rat) / 549755813888)
def q11EdgeS002G012082E2LogY : Rat := ((-303011507803 : Rat) / 1896011747749)
theorem q11EdgeS002G012082E2LogK_exact : logRed q11EdgeS002G012082E2LogArgument = q11EdgeS002G012082E2LogK := by
  have hBridge1 : q11EdgeS002G012082E2LogArgument = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := rfl
  have hInt2 : (1578322228818132263465305328127000025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-195382345987506875243952250293278339663999 : Int) * 285839142773136915080261080461459960664001 + (35384360221482178515884601040706980231811 : Int) * 1578322228818132263465305328127000025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G012082E2LogArgument.num = (285839142773136915080261080461459960664001 : Int) ∧ q11EdgeS002G012082E2LogArgument.den = (1578322228818132263465305328127000025000000 : Nat) := N3.canonical hInt2 (-195382345987506875243952250293278339663999) (35384360221482178515884601040706980231811) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 285839142773136915080261080461459960664001 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (285839142773136915080261080461459960664001 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 285839142773136915080261080461459960664001 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1578322228818132263465305328127000025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1578322228818132263465305328127000025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1578322228818132263465305328127000025000000 = 140 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (197290278602266532933163166015875003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (285839142773136915080261080461459960664001 : Int) * 8 * (197290278602266532933163166015875003125000 : Int) = (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G012082E2LogArgument / pow2z (-3 : Int)) = N3.frac (285839142773136915080261080461459960664001) (197290278602266532933163166015875003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (197290278602266532933163166015875003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197290278602266532933163166015875003124999 rfl
  have hInt42 : (4 : Int) * 197290278602266532933163166015875003125000 < (285839142773136915080261080461459960664001 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68356313910344613508130577320879869492002 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G012082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (137 : Int) - 140 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G012082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G012082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 285839142773136915080261080461459960664001 : Int) - (Nat.log2 1578322228818132263465305328127000025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G012082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G012082E2LogDown_exact : rdn (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK) = q11EdgeS002G012082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G012082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G012082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G012082E2LogArgument = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := rfl
  have hInt11 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (285839142773136915080261080461459960664001 : Int) * 4 * (394580557204533065866326332031750006250000 : Int) = (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK) = N3.frac (285839142773136915080261080461459960664001) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (394580557204533065866326332031750006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (796500119973 : Int) * 394580557204533065866326332031750006250000 ≤ (285839142773136915080261080461459960664001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164459723638507621182437759856169483641776 rfl
  have hInt19 : (285839142773136915080261080461459960664001 : Int) * 1099511627776 < ((796500119973 : Int)+1) * 394580557204533065866326332031750006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230120833566025444683888572175580522608223 rfl
  have hBridge20 : (rdn (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK)) = N3.frac (796500119973) 1099511627776 := root129_rdn_cert (796500119973 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G012082E2LogDown = N3.frac (796500119973) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (796500119973 : Int) * 1099511627776 = (796500119973 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK)) = q11EdgeS002G012082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G012082E2LogUp_exact : rup (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK) = q11EdgeS002G012082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G012082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G012082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G012082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G012082E2LogArgument = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := rfl
  have hInt18 : (1578322228818132263465305328127000025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (394580557204533065866326332031750006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (285839142773136915080261080461459960664001 : Int) * 4 * (394580557204533065866326332031750006250000 : Int) = (285839142773136915080261080461459960664001 : Int) * 1578322228818132263465305328127000025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK) = N3.frac (285839142773136915080261080461459960664001) (394580557204533065866326332031750006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (394580557204533065866326332031750006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((796500119974 : Int)-1) * 394580557204533065866326332031750006250000 < (285839142773136915080261080461459960664001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164459723638507621182437759856169483641775 rfl
  have hInt26 : (285839142773136915080261080461459960664001 : Int) * 1099511627776 ≤ (796500119974 : Int) * 394580557204533065866326332031750006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230120833566025444683888572175580522608224 rfl
  have hBridge27 : (rup (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK)) = N3.frac (796500119974) 1099511627776 := root129_rup_cert (796500119974 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G012082E2LogUp = N3.frac (398250059987) (549755813888) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (796500119974 : Int) * 549755813888 = (398250059987 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G012082E2LogArgument / pow2z q11EdgeS002G012082E2LogK)) = q11EdgeS002G012082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G012082E2LogY_exact : logCoordinate q11EdgeS002G012082E2LogDown = q11EdgeS002G012082E2LogY := by
  have hBridge1 : q11EdgeS002G012082E2LogDown = N3.frac (796500119973) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((796500119973 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-303011507803 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G012082E2LogDown - (1 : Rat)) = N3.frac (-303011507803) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((796500119973 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1896011747749 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G012082E2LogDown + (1 : Rat)) = N3.frac (1896011747749) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-303011507803 : Int) * 1099511627776 * (1896011747749 : Int) = (-303011507803 : Int) * 1099511627776 * (1896011747749 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G012082E2LogDown - (1 : Rat)) / (q11EdgeS002G012082E2LogDown + (1 : Rat))) = N3.frac (-303011507803) (1896011747749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G012082E2LogDown = ((q11EdgeS002G012082E2LogDown - (1 : Rat)) / (q11EdgeS002G012082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G012082E2LogDown = N3.frac (-303011507803) (1896011747749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt23 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-303011507803 : Int) * 1896011747749 = (-303011507803 : Int) * 1896011747749 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G012082E2LogDown = q11EdgeS002G012082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G012082E2LogH0 : Rat := ((299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924 : Rat) / 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495)
def q11EdgeS002G012082E2LogH1 : Rat := ((27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181 : Rat) / 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495)
def q11EdgeS002G012082E2LogH2 : Rat := ((4684796802070016565803380004111938373014789523943042028902006630941014731424 : Rat) / 22995949296824026470611401439903024492695944544379767220212923258681916995495)
def q11EdgeS002G012082E2LogH3 : Rat := ((186475052445159744076360033729695736636110036205385 : Rat) / 1279379213313984668009086979908159739390109511266099)
def q11EdgeS002G012082E2LogH4 : Rat := ((40369809788373821441218292 : Rat) / 355891194212619543050133099)
def q11EdgeS002G012082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082E2LogP1 : Rat := ((91815973861047529886809 : Rat) / 3594860547602217606567001)
def q11EdgeS002G012082E2LogP2 : Rat := ((8430173056052563253010745124489238076352202481 : Rat) / 12923022356706915838475626059678381205960702134001)
def q11EdgeS002G012082E2LogP3 : Rat := ((774024548958629320651618163846006987738387467324983022224539778973129 : Rat) / 46456463225907124183053336242228332308476655645211650949925097492286701001)
def q11EdgeS002G012082E2LogP4 : Rat := ((71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361 : Rat) / 167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001)
def q11EdgeS002G012082E2LogP5 : Rat := ((6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049 : Rat) / 600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001)
def q11EdgeS002G012082E2LogP6 : Rat := ((599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641 : Rat) / 2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001)
theorem q11EdgeS002G012082E2LogH6_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 6 0 = q11EdgeS002G012082E2LogH6 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G012082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G012082E2LogH5_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 5 1 = q11EdgeS002G012082E2LogH5 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3594860547602217606567001 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH6)) = q11EdgeS002G012082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 5 0 q11EdgeS002G012082E2LogH6 q11EdgeS002G012082E2LogH5 q11EdgeS002G012082E2LogH6_exact hBridge32
theorem q11EdgeS002G012082E2LogH4_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 4 2 = q11EdgeS002G012082E2LogH4 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH4 = N3.frac (40369809788373821441218292) (355891194212619543050133099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39543466023624393672237011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (1 : Int) * (39543466023624393672237011 : Int) = (91815973861047529886809 : Int) * 3594860547602217606567001 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH5) = N3.frac (91815973861047529886809) (39543466023624393672237011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39543466023624393672237011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (355891194212619543050133099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39543466023624393672237011 + (91815973861047529886809 : Int) * 9) * (355891194212619543050133099 : Int) = (40369809788373821441218292 : Int) * 9 * 39543466023624393672237011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH5)) = N3.frac (40369809788373821441218292) (355891194212619543050133099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (355891194212619543050133099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (355891194212619543050133099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40369809788373821441218292 : Int) * 355891194212619543050133099 = (40369809788373821441218292 : Int) * 355891194212619543050133099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH5)) = q11EdgeS002G012082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 4 1 q11EdgeS002G012082E2LogH5 q11EdgeS002G012082E2LogH4 q11EdgeS002G012082E2LogH5_exact hBridge32
theorem q11EdgeS002G012082E2LogH3_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 3 3 = q11EdgeS002G012082E2LogH3 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH3 = N3.frac (186475052445159744076360033729695736636110036205385) (1279379213313984668009086979908159739390109511266099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH4 = N3.frac (40369809788373821441218292) (355891194212619543050133099) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (355891194212619543050133099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (40369809788373821441218292 : Int) * (1279379213313984668009086979908159739390109511266099 : Int) = (3706593400304791503633322314244345294665820310228 : Int) * 3594860547602217606567001 * 355891194212619543050133099 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH4) = N3.frac (3706593400304791503633322314244345294665820310228) (1279379213313984668009086979908159739390109511266099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1279379213313984668009086979908159739390109511266099 + (3706593400304791503633322314244345294665820310228 : Int) * 7) * (1279379213313984668009086979908159739390109511266099 : Int) = (186475052445159744076360033729695736636110036205385 : Int) * 7 * 1279379213313984668009086979908159739390109511266099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH4)) = N3.frac (186475052445159744076360033729695736636110036205385) (1279379213313984668009086979908159739390109511266099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (186475052445159744076360033729695736636110036205385 : Int) * 1279379213313984668009086979908159739390109511266099 = (186475052445159744076360033729695736636110036205385 : Int) * 1279379213313984668009086979908159739390109511266099 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH4)) = q11EdgeS002G012082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 3 2 q11EdgeS002G012082E2LogH4 q11EdgeS002G012082E2LogH3 q11EdgeS002G012082E2LogH4_exact hBridge32
theorem q11EdgeS002G012082E2LogH2_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 2 4 = q11EdgeS002G012082E2LogH2 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH2 = N3.frac (4684796802070016565803380004111938373014789523943042028902006630941014731424) (22995949296824026470611401439903024492695944544379767220212923258681916995495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH3 = N3.frac (186475052445159744076360033729695736636110036205385) (1279379213313984668009086979908159739390109511266099) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1279379213313984668009086979908159739390109511266099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4599189859364805294122280287980604898539188908875953444042584651736383399099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (186475052445159744076360033729695736636110036205385 : Int) * (4599189859364805294122280287980604898539188908875953444042584651736383399099 : Int) = (17121388541042254336219943226266694895120123013417716971884395840926266465 : Int) * 3594860547602217606567001 * 1279379213313984668009086979908159739390109511266099 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH3) = N3.frac (17121388541042254336219943226266694895120123013417716971884395840926266465) (4599189859364805294122280287980604898539188908875953444042584651736383399099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4599189859364805294122280287980604898539188908875953444042584651736383399099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22995949296824026470611401439903024492695944544379767220212923258681916995495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4599189859364805294122280287980604898539188908875953444042584651736383399099 + (17121388541042254336219943226266694895120123013417716971884395840926266465 : Int) * 5) * (22995949296824026470611401439903024492695944544379767220212923258681916995495 : Int) = (4684796802070016565803380004111938373014789523943042028902006630941014731424 : Int) * 5 * 4599189859364805294122280287980604898539188908875953444042584651736383399099 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH3)) = N3.frac (4684796802070016565803380004111938373014789523943042028902006630941014731424) (22995949296824026470611401439903024492695944544379767220212923258681916995495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22995949296824026470611401439903024492695944544379767220212923258681916995495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22995949296824026470611401439903024492695944544379767220212923258681916995495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4684796802070016565803380004111938373014789523943042028902006630941014731424 : Int) * 22995949296824026470611401439903024492695944544379767220212923258681916995495 = (4684796802070016565803380004111938373014789523943042028902006630941014731424 : Int) * 22995949296824026470611401439903024492695944544379767220212923258681916995495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH3)) = q11EdgeS002G012082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 2 3 q11EdgeS002G012082E2LogH3 q11EdgeS002G012082E2LogH2 q11EdgeS002G012082E2LogH3_exact hBridge32
theorem q11EdgeS002G012082E2LogH1_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 1 5 = q11EdgeS002G012082E2LogH1 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH1 = N3.frac (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181) (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH2 = N3.frac (4684796802070016565803380004111938373014789523943042028902006630941014731424) (22995949296824026470611401439903024492695944544379767220212923258681916995495) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22995949296824026470611401439903024492695944544379767220212923258681916995495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (4684796802070016565803380004111938373014789523943042028902006630941014731424 : Int) * (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) = (430139180723179699559365677987257195726513837082205957144647019139925724494963513175404184255386016 : Int) * 3594860547602217606567001 * 22995949296824026470611401439903024492695944544379767220212923258681916995495 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH2) = N3.frac (430139180723179699559365677987257195726513837082205957144647019139925724494963513175404184255386016) (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 + (430139180723179699559365677987257195726513837082205957144647019139925724494963513175404184255386016 : Int) * 3) * (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) = (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181 : Int) * 3 * 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH2)) = N3.frac (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181) (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181 : Int) * 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 = (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181 : Int) * 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH2)) = q11EdgeS002G012082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 1 4 q11EdgeS002G012082E2LogH2 q11EdgeS002G012082E2LogH1 q11EdgeS002G012082E2LogH2_exact hBridge32
theorem q11EdgeS002G012082E2LogH0_exact : hsum (q11EdgeS002G012082E2LogY ^ 2) 0 6 = q11EdgeS002G012082E2LogH0 := by
  have hBridge1 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt2 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge6 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge8 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G012082E2LogH0 = N3.frac (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924) (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G012082E2LogH1 = N3.frac (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181) (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495) := rfl
  have hInt19 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (91815973861047529886809 : Int) * (27985882807994396601944051303436297735417789910238168212076492414131949883883911081468276618699606181 : Int) * (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) = (2569551084377152966080676149011546747341536508456923619429294894433855395134940603744510990510238912890901128375555806766429 : Int) * 3594860547602217606567001 * 82667230881813650707154056876347121619073828219467886764795536184976072478166842704878617303332660495 := rfl
  have hBridge23 : ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH1) = N3.frac (2569551084377152966080676149011546747341536508456923619429294894433855395134940603744510990510238912890901128375555806766429) (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 + (2569551084377152966080676149011546747341536508456923619429294894433855395134940603744510990510238912890901128375555806766429 : Int) * 1) * (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) = (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924 : Int) * 1 * 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH1)) = N3.frac (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924) (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924 : Int) * 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 = (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924 : Int) * 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G012082E2LogY ^ 2) * q11EdgeS002G012082E2LogH1)) = q11EdgeS002G012082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 0 5 q11EdgeS002G012082E2LogH1 q11EdgeS002G012082E2LogH0 q11EdgeS002G012082E2LogH1_exact hBridge32
theorem q11EdgeS002G012082E2LogP0_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G012082E2LogP0 := by
  have hBridge1 : q11EdgeS002G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G012082E2LogP1_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G012082E2LogP1 := by
  have hBridge1 : q11EdgeS002G012082E2LogP1 = N3.frac (91815973861047529886809) (3594860547602217606567001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (91815973861047529886809 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP0 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91815973861047529886809 : Int) * 3594860547602217606567001 = (91815973861047529886809 : Int) * 3594860547602217606567001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP0 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 0 q11EdgeS002G012082E2LogP0 q11EdgeS002G012082E2LogP1 q11EdgeS002G012082E2LogP0_exact hBridge19
theorem q11EdgeS002G012082E2LogP2_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G012082E2LogP2 := by
  have hBridge1 : q11EdgeS002G012082E2LogP2 = N3.frac (8430173056052563253010745124489238076352202481) (12923022356706915838475626059678381205960702134001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP1 = N3.frac (91815973861047529886809) (3594860547602217606567001) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12923022356706915838475626059678381205960702134001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91815973861047529886809 : Int) * (91815973861047529886809 : Int) * (12923022356706915838475626059678381205960702134001 : Int) = (8430173056052563253010745124489238076352202481 : Int) * 3594860547602217606567001 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP1 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (8430173056052563253010745124489238076352202481) (12923022356706915838475626059678381205960702134001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12923022356706915838475626059678381205960702134001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12923022356706915838475626059678381205960702134001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8430173056052563253010745124489238076352202481 : Int) * 12923022356706915838475626059678381205960702134001 = (8430173056052563253010745124489238076352202481 : Int) * 12923022356706915838475626059678381205960702134001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP1 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 1 q11EdgeS002G012082E2LogP1 q11EdgeS002G012082E2LogP2 q11EdgeS002G012082E2LogP1_exact hBridge19
theorem q11EdgeS002G012082E2LogP3_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G012082E2LogP3 := by
  have hBridge1 : q11EdgeS002G012082E2LogP3 = N3.frac (774024548958629320651618163846006987738387467324983022224539778973129) (46456463225907124183053336242228332308476655645211650949925097492286701001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP2 = N3.frac (8430173056052563253010745124489238076352202481) (12923022356706915838475626059678381205960702134001) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (12923022356706915838475626059678381205960702134001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (46456463225907124183053336242228332308476655645211650949925097492286701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8430173056052563253010745124489238076352202481 : Int) * (91815973861047529886809 : Int) * (46456463225907124183053336242228332308476655645211650949925097492286701001 : Int) = (774024548958629320651618163846006987738387467324983022224539778973129 : Int) * 12923022356706915838475626059678381205960702134001 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP2 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (774024548958629320651618163846006987738387467324983022224539778973129) (46456463225907124183053336242228332308476655645211650949925097492286701001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (46456463225907124183053336242228332308476655645211650949925097492286701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (46456463225907124183053336242228332308476655645211650949925097492286701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (774024548958629320651618163846006987738387467324983022224539778973129 : Int) * 46456463225907124183053336242228332308476655645211650949925097492286701001 = (774024548958629320651618163846006987738387467324983022224539778973129 : Int) * 46456463225907124183053336242228332308476655645211650949925097492286701001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP2 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 2 q11EdgeS002G012082E2LogP2 q11EdgeS002G012082E2LogP3 q11EdgeS002G012082E2LogP2_exact hBridge19
theorem q11EdgeS002G012082E2LogP4_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G012082E2LogP4 := by
  have hBridge1 : q11EdgeS002G012082E2LogP4 = N3.frac (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361) (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP3 = N3.frac (774024548958629320651618163846006987738387467324983022224539778973129) (46456463225907124183053336242228332308476655645211650949925097492286701001) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (46456463225907124183053336242228332308476655645211650949925097492286701001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (774024548958629320651618163846006987738387467324983022224539778973129 : Int) * (91815973861047529886809 : Int) * (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 : Int) = (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361 : Int) * 46456463225907124183053336242228332308476655645211650949925097492286701001 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP3 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361) (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361 : Int) * 167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 = (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361 : Int) * 167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP3 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 3 q11EdgeS002G012082E2LogP3 q11EdgeS002G012082E2LogP4 q11EdgeS002G012082E2LogP3_exact hBridge19
theorem q11EdgeS002G012082E2LogP5_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G012082E2LogP5 := by
  have hBridge1 : q11EdgeS002G012082E2LogP5 = N3.frac (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049) (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP4 = N3.frac (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361) (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71067817754994613774536551749472152792861420334434461368063267048015708792457779699622555361 : Int) * (91815973861047529886809 : Int) * (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 : Int) = (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049 : Int) * 167004506831946769105361731063327518422371370140339165181405123606012267632660288292684075360268001 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP4 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049) (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049 : Int) * 600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 = (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049 : Int) * 600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP4 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 4 q11EdgeS002G012082E2LogP4 q11EdgeS002G012082E2LogP5 q11EdgeS002G012082E2LogP4_exact hBridge19
theorem q11EdgeS002G012082E2LogP6_exact : (q11EdgeS002G012082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G012082E2LogP6 := by
  have hBridge1 : q11EdgeS002G012082E2LogP6 = N3.frac (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641) (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001) := rfl
  have hBridge2 : q11EdgeS002G012082E2LogP5 = N3.frac (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049) (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001) := rfl
  have hBridge3 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hInt4 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge8 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge10 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge9.trans hBridge8
  have hInt11 : (600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6525160897354275005852296117305717395927847899169510639719429868348725880776034301053600398933635936897331666133049 : Int) * (91815973861047529886809 : Int) * (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 : Int) = (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641 : Int) * 600357912881930453851220723151466807990480660112718267751407302199438669161824240547120499234678295441480893493972922835001 * 3594860547602217606567001 := rfl
  have hBridge15 : (q11EdgeS002G012082E2LogP5 * (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641) (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641 : Int) * 2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 = (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641 : Int) * 2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 := rfl
  have hBridge19 : (q11EdgeS002G012082E2LogP5 * (q11EdgeS002G012082E2LogY ^ 2)) = q11EdgeS002G012082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2LogY ^ 2) 5 q11EdgeS002G012082E2LogP5 q11EdgeS002G012082E2LogP6 q11EdgeS002G012082E2LogP5_exact hBridge19
def q11EdgeS002G012082E2LogPositive : QI := ⟨((-939361418681 : Rat) / 549755813888), ((-1878722837159 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082E2LogPositive_exact : logPos q11EdgeS002G012082E2LogArgument q11EdgeS002G012082E2LogK = q11EdgeS002G012082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G012082E2LogArgument q11EdgeS002G012082E2LogK q11EdgeS002G012082E2LogDown q11EdgeS002G012082E2LogUp q11EdgeS002G012082E2LogY q11EdgeS002G012082E2LogH0 q11EdgeS002G012082E2LogP6 q11EdgeS002G012082E2LogPositive
    q11EdgeS002G012082E2LogDown_exact q11EdgeS002G012082E2LogUp_exact q11EdgeS002G012082E2LogY_exact q11EdgeS002G012082E2LogH0_exact q11EdgeS002G012082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2LogDown = N3.frac (796500119973) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082E2LogUp = N3.frac (398250059987) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G012082E2LogY = N3.frac (-303011507803) (1896011747749) := rfl
  have hBridge7 : q11EdgeS002G012082E2LogH0 = N3.frac (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924) (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495) := rfl
  have hBridge8 : q11EdgeS002G012082E2LogP6 = N3.frac (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641) (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (796500119973 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 796500119972 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G012082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1896011747749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1896011747748 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-303011507803 : Int) * 1 < (0 : Int) * 1896011747749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303011507802 rfl
  have hBridge16 : q11EdgeS002G012082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G012082E2LogY) = N3.frac (303011507803) (1896011747749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-303011507803) (1896011747749))
  have hInt18 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-303011507803 : Int) * (299746717960932727622434934108987616702629463264252466156375909483155996630237939674569158111675995156423943407892152610091924 : Int) * (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) = (-90826704968342807445123516674625292070919180738513737999704692314556544969989585163447355733819251551748543933516543412395335845673282972 : Int) * 1896011747749 * 297177166876555574656354257959976069955287926755795542536946614588722141235102999070824647121165756243533042279516596803325495 := rfl
  have hBridge22 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0) = N3.frac (-90826704968342807445123516674625292070919180738513737999704692314556544969989585163447355733819251551748543933516543412395335845673282972) (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-90826704968342807445123516674625292070919180738513737999704692314556544969989585163447355733819251551748543933516543412395335845673282972 : Int) * (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) = (-181653409936685614890247033349250584141838361477027475999409384629113089939979170326894711467638503103497087867033086824790671691346565944 : Int) * 1 * 563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) = N3.frac (-181653409936685614890247033349250584141838361477027475999409384629113089939979170326894711467638503103497087867033086824790671691346565944) (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4091978195499122344044272315276144664923811481145661828213835845214270439576255274565206265237628310160639771320639336398533533859371849963626292708729132845749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303011507803 : Int) * (599114002390609558152801803891973955617392561486008545352819056451939072383147196493629432727838868512258882658703150772977624197704050641 : Int) * (4091978195499122344044272315276144664923811481145661828213835845214270439576255274565206265237628310160639771320639336398533533859371849963626292708729132845749 : Int) = (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 1896011747749 * 2158202975460060963126873840984760606562964394349821239185507924526759276510807702531924922742167241976880276723283407554116942716040176447974402001 := rfl
  have hBridge32 : ((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) = N3.frac (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723) (4091978195499122344044272315276144664923811481145661828213835845214270439576255274565206265237628310160639771320639336398533533859371849963626292708729132845749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1896011747749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-303011507803 : Int) * (-303011507803 : Int) * (3594860547602217606567001 : Int) = (91815973861047529886809 : Int) * 1896011747749 * 1896011747749 := rfl
  have hBridge37 : (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) = N3.frac (91815973861047529886809) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G012082E2LogY ^ 2) = (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogY) := pow_two q11EdgeS002G012082E2LogY
  have hBridge39 : (q11EdgeS002G012082E2LogY ^ 2) = N3.frac (91815973861047529886809) (3594860547602217606567001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3594860547602217606567001 - (91815973861047529886809 : Int) * 1) * (3594860547602217606567001 : Int) = (3503044573741170076680192 : Int) * 1 * 3594860547602217606567001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2)) = N3.frac (3503044573741170076680192) (3594860547602217606567001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4091978195499122344044272315276144664923811481145661828213835845214270439576255274565206265237628310160639771320639336398533533859371849963626292708729132845749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3594860547602217606567001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3987465389490966388624999701189464155429598958733554851125256634564654494418506640764247486193651398470024694199715120865464278050135462580165511915937944567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3503044573741170076680192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 3594860547602217606567001 * (3987465389490966388624999701189464155429598958733554851125256634564654494418506640764247486193651398470024694199715120865464278050135462580165511915937944567808 : Int) = (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 4091978195499122344044272315276144664923811481145661828213835845214270439576255274565206265237628310160639771320639336398533533859371849963626292708729132845749 * (3503044573741170076680192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))) = N3.frac (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723) (3987465389490966388624999701189464155429598958733554851125256634564654494418506640764247486193651398470024694199715120865464278050135462580165511915937944567808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3987465389490966388624999701189464155429598958733554851125256634564654494418506640764247486193651398470024694199715120865464278050135462580165511915937944567808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * (1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 : Int) = (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 1 * 3987465389490966388624999701189464155429598958733554851125256634564654494418506640764247486193651398470024694199715120865464278050135462580165511915937944567808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2)))) = N3.frac (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723) (1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G012082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G012082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G012082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G012082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((398250059987 : Int) * 1099511627776 - (796500119973 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (796500119973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (796500119973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (796500119973 : Int) = (1 : Int) * 1099511627776 * (796500119973 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) / q11EdgeS002G012082E2LogDown) = N3.frac (1) (796500119973) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-181653409936685614890247033349250584141838361477027475999409384629113089939979170326894711467638503103497087867033086824790671691346565944 : Int) * 1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 - (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755) * (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) = (-106056665360001656909767591781285017455079053852678924844137926449997056139363445428062260930305738798643665035828212464306166770172952669162658970678178831964503 : Int) * 563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 * 1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) = N3.frac (-106056665360001656909767591781285017455079053852678924844137926449997056139363445428062260930305738798643665035828212464306166770172952669162658970678178831964503) (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G012082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-106056665360001656909767591781285017455079053852678924844137926449997056139363445428062260930305738798643665035828212464306166770172952669162658970678178831964503 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) * (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Int) = (-53606055268334979935173517135918068740324601753354276524549563436215686855486112287906254894876841495498607467753193282900220190891808574472074926612101448505175012502141014951 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogK : Rat) * L2.hi)) = N3.frac (-53606055268334979935173517135918068740324601753354276524549563436215686855486112287906254894876841495498607467753193282900220190891808574472074926612101448505175012502141014951) (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-181653409936685614890247033349250584141838361477027475999409384629113089939979170326894711467638503103497087867033086824790671691346565944 : Int) * 1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 + (181538437210268748784144086066325342021632321827231835615500410912133833725906588536026969094802010881529023423893691156306794856127002555490078651723 : Int) * 563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755) * (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) = (-106056665300093972630378904682517469053191690985540258641151420696881920538359280298513086713416838997359001444923634734421248688591710366640748127366452876895913 : Int) * 563451399560714366437323286703192223686141750292774606120379824132271767827701258778305762222907666865630392371017373687925718190280560755 * 1993732694745483194312499850594732077714799479366777425562628317282327247209253320382123743096825699235012347099857560432732139025067731290082755957968972283904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) = N3.frac (-106056665300093972630378904682517469053191690985540258641151420696881920538359280298513086713416838997359001444923634734421248688591710366640748127366452876895913) (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (796500119973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-106056665300093972630378904682517469053191690985540258641151420696881920538359280298513086713416838997359001444923634734421248688591710366640748127366452876895913 : Int) * 796500119973 + (1 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) * (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) = (-106056665299680958386709793732928875807296106173246542095286432475717323156599905139728390074387786212200901700289514992698425432145851914211168639194546134541993 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 * 796500119973 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) / q11EdgeS002G012082E2LogDown)) = N3.frac (-106056665299680958386709793732928875807296106173246542095286432475717323156599905139728390074387786212200901700289514992698425432145851914211168639194546134541993) (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G012082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-106056665299680958386709793732928875807296106173246542095286432475717323156599905139728390074387786212200901700289514992698425432145851914211168639194546134541993 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160) * (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Int) = (-53606055262582349842198307915258607613815309853660916736179681062170241457803997912502179382229498224036275298147876171660281892421306317135049099455852874367655432665664711769 : Int) * 328965894633004727061562475348130792822941914095518275217833672351583995789526797863050417610976240373777037271476497471400802939136175662863654733064880426844160 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) / q11EdgeS002G012082E2LogDown)) + ((q11EdgeS002G012082E2LogK : Rat) * L2.lo)) = N3.frac (-53606055262582349842198307915258607613815309853660916736179681062170241457803997912502179382229498224036275298147876171660281892421306317135049099455852874367655432665664711769) (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1878722837362 : Int) * 31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 ≤ (-53606055268334979935173517135918068740324601753354276524549563436215686855486112287906254894876841495498607467753193282900220190891808574472074926612101448505175012502141014951 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17333673589400146020592727139964631328937742781040562934230279225527784690833312162501751687908728352303071513873378914100950170524834103883929371310404236009781966133237121024 rfl
  have hInt115 : (-53606055268334979935173517135918068740324601753354276524549563436215686855486112287906254894876841495498607467753193282900220190891808574472074926612101448505175012502141014951 : Int) * 1099511627776 < ((-1878722837362 : Int)+1) * 31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14038958879109978859393318253800893804475754580668867304286878553363206118562172558019261344143906876214178286949498728664171569733971711132212017875012979990218033866762878975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogK : Rat) * L2.hi))) = N3.frac (-1878722837362) 1099511627776 := root129_rdn_cert (-1878722837362 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1878722837159 : Int)-1) * 31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 < (-53606055262582349842198307915258607613815309853660916736179681062170241457803997912502179382229498224036275298147876171660281892421306317135049099455852874367655432665664711769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5145592470729433284860028982554755800388611884727897414123371293936875494890003272559194660666303863770540191742719328652026723161765721743063595479295105085429977824945504255 rfl
  have hInt119 : (-53606055262582349842198307915258607613815309853660916736179681062170241457803997912502179382229498224036275298147876171660281892421306317135049099455852874367655432665664711769 : Int) * 1099511627776 ≤ (-1878722837159 : Int) * 31372632468510124879986045393765525133413497361709430238517157778890990809395484720521013032052635228517249800822877642765121740258805815016141389185417216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26227039997780691595126016411210769333024885476981532824393786484954115314505481447961818371386331364746709609080158314113095017097040093273077793706122110914570022175054495744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) / q11EdgeS002G012082E2LogDown)) + ((q11EdgeS002G012082E2LogK : Rat) * L2.lo))) = N3.frac (-1878722837159) 1099511627776 := root129_rup_cert (-1878722837159 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G012082E2LogPositive.lo = N3.frac (-939361418681) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G012082E2LogPositive.hi = N3.frac (-1878722837159) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1878722837362 : Int) * 549755813888 = (-939361418681 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogK : Rat) * L2.hi))) = q11EdgeS002G012082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1878722837159 : Int) * 1099511627776 = (-1878722837159 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G012082E2LogY * q11EdgeS002G012082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G012082E2LogY) * q11EdgeS002G012082E2LogP6) / ((1 : Rat) - (q11EdgeS002G012082E2LogY ^ 2))))) + ((q11EdgeS002G012082E2LogUp - q11EdgeS002G012082E2LogDown) / q11EdgeS002G012082E2LogDown)) + ((q11EdgeS002G012082E2LogK : Rat) * L2.lo))) = q11EdgeS002G012082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G012082E2LogValue : QI := ⟨((-939361418681 : Rat) / 549755813888), ((-1878722837159 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G012082E2LogValue_exact : logI q11EdgeS002G012082E2LogArgument = q11EdgeS002G012082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G012082E2LogArgument q11EdgeS002G012082E2LogK q11EdgeS002G012082E2LogPositive q11EdgeS002G012082E2LogValue q11EdgeS002G012082E2LogK_exact q11EdgeS002G012082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2LogArgument = N3.frac (285839142773136915080261080461459960664001) (1578322228818132263465305328127000025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1578322228818132263465305328127000025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578322228818132263465305328127000024999999 rfl
  have hInt7 : (0 : Int) * 1578322228818132263465305328127000025000000 < (285839142773136915080261080461459960664001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 285839142773136915080261080461459960664000 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G012082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082E2LogPositive.lo = N3.frac (-939361418681) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G012082E2LogPositive.hi = N3.frac (-1878722837159) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G012082E2LogValue.lo = N3.frac (-939361418681) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G012082E2LogValue.hi = N3.frac (-1878722837159) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-939361418681 : Int) * 549755813888 = (-939361418681 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G012082E2LogPositive.lo = q11EdgeS002G012082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1878722837159 : Int) * 1099511627776 = (-1878722837159 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G012082E2LogPositive.hi = q11EdgeS002G012082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G012082E2AtanMagnitude : Rat := ((494425894498868332001 : Rat) / 203426098675000000000)
def q11EdgeS002G012082E2AtanReduced : Rat := ((203426098675000000000 : Rat) / 494425894498868332001)
def q11EdgeS002G012082E2AtanRatio : Rat := ((-87573697148868332001 : Rat) / 1192277887672736664002)
def q11EdgeS002G012082E2AtanDown : Rat := ((-80759946401 : Rat) / 1099511627776)
def q11EdgeS002G012082E2AtanUp : Rat := ((-2523748325 : Rat) / 34359738368)
def q11EdgeS002G012082E2AtanIndex : Nat := 2
theorem q11EdgeS002G012082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G012082E2AtanArgument = q11EdgeS002G012082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G012082E2AtanArgument = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (0 : Int) * 203426098675000000000 ≤ (494425894498868332001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494425894498868332001 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G012082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G012082E2AtanMagnitude = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (494425894498868332001 : Int) * 203426098675000000000 = (494425894498868332001 : Int) * 203426098675000000000 := rfl
  have hBridge11 : q11EdgeS002G012082E2AtanArgument = q11EdgeS002G012082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G012082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G012082E2AtanMagnitude = q11EdgeS002G012082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G012082E2AtanMagnitude = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt5 : (1 : Int) * 203426098675000000000 < (494425894498868332001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290999795823868332000 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (203426098675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 203426098675000000000 * (494425894498868332001 : Int) = (203426098675000000000 : Int) * 1 * (494425894498868332001 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G012082E2AtanMagnitude) = N3.frac (203426098675000000000) (494425894498868332001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G012082E2AtanReduced = N3.frac (203426098675000000000) (494425894498868332001) := rfl
  have hInt14 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (203426098675000000000 : Int) * 494425894498868332001 = (203426098675000000000 : Int) * 494425894498868332001 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G012082E2AtanMagnitude) = q11EdgeS002G012082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G012082E2AtanIndex_exact : atIdx q11EdgeS002G012082E2AtanReduced = q11EdgeS002G012082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G012082E2AtanReduced = N3.frac (203426098675000000000) (494425894498868332001) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (494425894498868332001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494425894498868332000 rfl
  have hInt12 : (1 : Int) * 494425894498868332001 ≤ (203426098675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1132982894901131667999 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G012082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (494425894498868332001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494425894498868332000 rfl
  have hInt24 : (3 : Int) * 494425894498868332001 ≤ (203426098675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144131105903395003997 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G012082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (494425894498868332001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 494425894498868332000 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (203426098675000000000 : Int) * 8 < (5 : Int) * 494425894498868332001 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 844720683094341660004 rfl
  have hBridge37 : q11EdgeS002G012082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G012082E2AtanIndex]
theorem q11EdgeS002G012082E2AtanRatio_exact : (q11EdgeS002G012082E2AtanReduced - (q11EdgeS002G012082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G012082E2AtanReduced * ((q11EdgeS002G012082E2AtanIndex : Rat) / 4)) = q11EdgeS002G012082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G012082E2AtanReduced = N3.frac (203426098675000000000) (494425894498868332001) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G012082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G012082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G012082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (988851788997736664002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((203426098675000000000 : Int) * 2 - (1 : Int) * 494425894498868332001) * (988851788997736664002 : Int) = (-87573697148868332001 : Int) * 494425894498868332001 * 2 := rfl
  have hBridge16 : (q11EdgeS002G012082E2AtanReduced - ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-87573697148868332001) (988851788997736664002) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (203426098675000000000 : Int) * (1 : Int) * (494425894498868332001 : Int) = (101713049337500000000 : Int) * 494425894498868332001 * 2 := rfl
  have hBridge22 : (q11EdgeS002G012082E2AtanReduced * ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (101713049337500000000) (494425894498868332001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 494425894498868332001 + (101713049337500000000 : Int) * 1) * (494425894498868332001 : Int) = (596138943836368332001 : Int) * 1 * 494425894498868332001 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G012082E2AtanReduced * ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (596138943836368332001) (494425894498868332001) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (988851788997736664002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (494425894498868332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1192277887672736664002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (596138943836368332001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-87573697148868332001 : Int) * 494425894498868332001 * (1192277887672736664002 : Int) = (-87573697148868332001 : Int) * 988851788997736664002 * (596138943836368332001 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G012082E2AtanReduced - ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082E2AtanReduced * ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-87573697148868332001) (1192277887672736664002) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G012082E2AtanRatio = N3.frac (-87573697148868332001) (1192277887672736664002) := rfl
  have hInt35 : (1192277887672736664002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1192277887672736664002 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-87573697148868332001 : Int) * 1192277887672736664002 = (-87573697148868332001 : Int) * 1192277887672736664002 := rfl
  have hBridge38 : ((q11EdgeS002G012082E2AtanReduced - ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G012082E2AtanReduced * ((q11EdgeS002G012082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G012082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G012082E2AtanDown_exact : rdn q11EdgeS002G012082E2AtanRatio = q11EdgeS002G012082E2AtanDown := by
  have hBridge1 : q11EdgeS002G012082E2AtanRatio = N3.frac (-87573697148868332001) (1192277887672736664002) := rfl
  have hInt2 : 0 < (1192277887672736664002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-80759946401 : Int) * 1192277887672736664002 ≤ (-87573697148868332001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1033041699071564897026 rfl
  have hInt4 : (-87573697148868332001 : Int) * 1099511627776 < ((-80759946401 : Int)+1) * 1192277887672736664002 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159236188601171766975 rfl
  have hBridge5 : (rdn q11EdgeS002G012082E2AtanRatio) = N3.frac (-80759946401) 1099511627776 := root129_rdn_cert (-80759946401 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80759946401 : Int) * 1099511627776 = (-80759946401 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G012082E2AtanRatio) = q11EdgeS002G012082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G012082E2AtanUp_exact : rup q11EdgeS002G012082E2AtanRatio = q11EdgeS002G012082E2AtanUp := by
  have hBridge1 : q11EdgeS002G012082E2AtanRatio = N3.frac (-87573697148868332001) (1192277887672736664002) := rfl
  have hInt2 : 0 < (1192277887672736664002 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-80759946400 : Int)-1) * 1192277887672736664002 < (-87573697148868332001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1033041699071564897025 rfl
  have hInt4 : (-87573697148868332001 : Int) * 1099511627776 ≤ (-80759946400 : Int) * 1192277887672736664002 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159236188601171766976 rfl
  have hBridge5 : (rup q11EdgeS002G012082E2AtanRatio) = N3.frac (-80759946400) 1099511627776 := root129_rup_cert (-80759946400 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G012082E2AtanUp = N3.frac (-2523748325) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80759946400 : Int) * 34359738368 = (-2523748325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G012082E2AtanRatio) = q11EdgeS002G012082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G012082E2AtanH0 : Rat := ((8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G012082E2AtanH1 : Rat := ((2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G012082E2AtanH2 : Rat := ((1219726308060393723014757389235492740047352061727012203750332005412233033093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G012082E2AtanH3 : Rat := ((144084211013612931246615818581494524603861588006335 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G012082E2AtanH4 : Rat := ((13239484495276689386092727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G012082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G012082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G012082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G012082E2AtanP1 : Rat := ((6522168942692392852801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G012082E2AtanP2 : Rat := ((42538687717021205684882327675693907253545601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G012082E2AtanP3 : Rat := ((277444507890846075816132526901046124085066618213460887498534078401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G012082E2AtanP4 : Rat := ((1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G012082E2AtanP5 : Rat := ((11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G012082E2AtanP6 : Rat := ((76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G012082E2AtanH6_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 6 0 = q11EdgeS002G012082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G012082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G012082E2AtanH5_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 5 1 = q11EdgeS002G012082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6522168942692392852801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH6)) = q11EdgeS002G012082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 5 0 q11EdgeS002G012082E2AtanH6 q11EdgeS002G012082E2AtanH5 q11EdgeS002G012082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_335f227237b00ff7 : q11EdgeS002G012082E2AtanH4 = N3.frac (13239484495276689386092727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanH4_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 4 2 = q11EdgeS002G012082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH4 = N3.frac (13239484495276689386092727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_335f227237b00ff7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6522168942692392852801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6522168942692392852801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH5) = N3.frac (-6522168942692392852801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6522168942692392852801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239484495276689386092727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH5)) = N3.frac (13239484495276689386092727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239484495276689386092727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239484495276689386092727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH5)) = q11EdgeS002G012082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 4 1 q11EdgeS002G012082E2AtanH5 q11EdgeS002G012082E2AtanH4 q11EdgeS002G012082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50a669cc8e1230d2 : q11EdgeS002G012082E2AtanH3 = N3.frac (144084211013612931246615818581494524603861588006335) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanH3_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 3 3 = q11EdgeS002G012082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH3 = N3.frac (144084211013612931246615818581494524603861588006335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50a669cc8e1230d2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH4 = N3.frac (13239484495276689386092727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_335f227237b00ff7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6522168942692392852801 : Int) * (13239484495276689386092727 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-86350154592351093649854265345356334582247678327 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH4) = N3.frac (-86350154592351093649854265345356334582247678327) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-86350154592351093649854265345356334582247678327 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144084211013612931246615818581494524603861588006335 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH4)) = N3.frac (144084211013612931246615818581494524603861588006335) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144084211013612931246615818581494524603861588006335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144084211013612931246615818581494524603861588006335 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH4)) = q11EdgeS002G012082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 3 2 q11EdgeS002G012082E2AtanH4 q11EdgeS002G012082E2AtanH3 q11EdgeS002G012082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_226ca4bd564187dd : q11EdgeS002G012082E2AtanH2 = N3.frac (1219726308060393723014757389235492740047352061727012203750332005412233033093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanH2_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 2 4 = q11EdgeS002G012082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH2 = N3.frac (1219726308060393723014757389235492740047352061727012203750332005412233033093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_226ca4bd564187dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH3 = N3.frac (144084211013612931246615818581494524603861588006335) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50a669cc8e1230d2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6522168942692392852801 : Int) * (144084211013612931246615818581494524603861588006335 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-939741566205323477293555755869958284218855761558346845588218416710494335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH3) = N3.frac (-939741566205323477293555755869958284218855761558346845588218416710494335) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-939741566205323477293555755869958284218855761558346845588218416710494335 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219726308060393723014757389235492740047352061727012203750332005412233033093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH3)) = N3.frac (1219726308060393723014757389235492740047352061727012203750332005412233033093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219726308060393723014757389235492740047352061727012203750332005412233033093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219726308060393723014757389235492740047352061727012203750332005412233033093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH3)) = q11EdgeS002G012082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 2 3 q11EdgeS002G012082E2AtanH3 q11EdgeS002G012082E2AtanH2 q11EdgeS002G012082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a3f164f9d8b93768 : q11EdgeS002G012082E2AtanH1 = N3.frac (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanH1_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 1 5 = q11EdgeS002G012082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH1 = N3.frac (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3f164f9d8b93768
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH2 = N3.frac (1219726308060393723014757389235492740047352061727012203750332005412233033093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_226ca4bd564187dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6522168942692392852801 : Int) * (1219726308060393723014757389235492740047352061727012203750332005412233033093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-7955261045016353978612968622614197152158976813019896271600566354525076443683894199413071310743493 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH2) = N3.frac (-7955261045016353978612968622614197152158976813019896271600566354525076443683894199413071310743493) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-7955261045016353978612968622614197152158976813019896271600566354525076443683894199413071310743493 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH2)) = N3.frac (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH2)) = q11EdgeS002G012082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 1 4 q11EdgeS002G012082E2AtanH2 q11EdgeS002G012082E2AtanH1 q11EdgeS002G012082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc857243ccef3d36 : q11EdgeS002G012082E2AtanH0 = N3.frac (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanH0_exact : hsum (-q11EdgeS002G012082E2AtanDown ^ 2) 0 6 = q11EdgeS002G012082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge8 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (-6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G012082E2AtanH0 = N3.frac (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc857243ccef3d36
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G012082E2AtanH1 = N3.frac (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a3f164f9d8b93768
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6522168942692392852801 : Int) * (2459109765443634791187637102003218495213964746508914053017232490680138706832955941077108139101001787 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16038729338848049712520978261489461641462817200148265578465484948052426095793836304961950087825890221405218316777928955387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH1) = N3.frac (-16038729338848049712520978261489461641462817200148265578465484948052426095793836304961950087825890221405218316777928955387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16038729338848049712520978261489461641462817200148265578465484948052426095793836304961950087825890221405218316777928955387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH1)) = N3.frac (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G012082E2AtanDown ^ 2)) * q11EdgeS002G012082E2AtanH1)) = q11EdgeS002G012082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G012082E2AtanDown ^ 2) 0 5 q11EdgeS002G012082E2AtanH1 q11EdgeS002G012082E2AtanH0 q11EdgeS002G012082E2AtanH1_exact hBridge33
theorem q11EdgeS002G012082E2AtanP0_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G012082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G012082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eba82677c9ac76f6 : q11EdgeS002G012082E2AtanP1 = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP1_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G012082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP1 = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eba82677c9ac76f6
  have hBridge2 : q11EdgeS002G012082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP0 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6522168942692392852801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6522168942692392852801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP0 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 0 q11EdgeS002G012082E2AtanP0 q11EdgeS002G012082E2AtanP1 q11EdgeS002G012082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f3f484b54bad8e0e : q11EdgeS002G012082E2AtanP2 = N3.frac (42538687717021205684882327675693907253545601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP2_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G012082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP2 = N3.frac (42538687717021205684882327675693907253545601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3f484b54bad8e0e
  have hBridge2 : q11EdgeS002G012082E2AtanP1 = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eba82677c9ac76f6
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6522168942692392852801 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42538687717021205684882327675693907253545601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP1 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (42538687717021205684882327675693907253545601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42538687717021205684882327675693907253545601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42538687717021205684882327675693907253545601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP1 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 1 q11EdgeS002G012082E2AtanP1 q11EdgeS002G012082E2AtanP2 q11EdgeS002G012082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4c929b1cc533fa03 : q11EdgeS002G012082E2AtanP3 = N3.frac (277444507890846075816132526901046124085066618213460887498534078401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP3_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G012082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP3 = N3.frac (277444507890846075816132526901046124085066618213460887498534078401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c929b1cc533fa03
  have hBridge2 : q11EdgeS002G012082E2AtanP2 = N3.frac (42538687717021205684882327675693907253545601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f3f484b54bad8e0e
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42538687717021205684882327675693907253545601 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (277444507890846075816132526901046124085066618213460887498534078401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP2 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (277444507890846075816132526901046124085066618213460887498534078401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (277444507890846075816132526901046124085066618213460887498534078401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (277444507890846075816132526901046124085066618213460887498534078401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP2 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 2 q11EdgeS002G012082E2AtanP2 q11EdgeS002G012082E2AtanP3 q11EdgeS002G012082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80e25f1c7cb3a8db : q11EdgeS002G012082E2AtanP4 = N3.frac (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP4_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G012082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP4 = N3.frac (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80e25f1c7cb3a8db
  have hBridge2 : q11EdgeS002G012082E2AtanP3 = N3.frac (277444507890846075816132526901046124085066618213460887498534078401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4c929b1cc533fa03
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (277444507890846075816132526901046124085066618213460887498534078401 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP3 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP3 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 3 q11EdgeS002G012082E2AtanP3 q11EdgeS002G012082E2AtanP4 q11EdgeS002G012082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0f330deddb6c0ec4 : q11EdgeS002G012082E2AtanP5 = N3.frac (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP5_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G012082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP5 = N3.frac (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f330deddb6c0ec4
  have hBridge2 : q11EdgeS002G012082E2AtanP4 = N3.frac (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80e25f1c7cb3a8db
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1809539952686250796103069339457890472456803864999349238561646726550138548991585786451201 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP4 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP4 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 4 q11EdgeS002G012082E2AtanP4 q11EdgeS002G012082E2AtanP5 q11EdgeS002G012082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9a296e38d9e43910 : q11EdgeS002G012082E2AtanP6 = N3.frac (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanP6_exact : (q11EdgeS002G012082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G012082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G012082E2AtanP6 = N3.frac (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a296e38d9e43910
  have hBridge2 : q11EdgeS002G012082E2AtanP5 = N3.frac (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0f330deddb6c0ec4
  have hBridge3 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80759946401 : Int) * (-80759946401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6522168942692392852801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G012082E2AtanDown ^ 2) = (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanDown) := pow_two q11EdgeS002G012082E2AtanDown
  have hBridge10 : (q11EdgeS002G012082E2AtanDown ^ 2) = N3.frac (6522168942692392852801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11802125279971326942864033228687469909875036063918080597287543325577486144930259814618754345225212234162664001 : Int) * (6522168942692392852801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G012082E2AtanP5 * (q11EdgeS002G012082E2AtanDown ^ 2)) = N3.frac (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G012082E2AtanP5 * (q11EdgeS002G012082E2AtanDown ^ 2)) = q11EdgeS002G012082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G012082E2AtanDown ^ 2) 5 q11EdgeS002G012082E2AtanP5 q11EdgeS002G012082E2AtanP6 q11EdgeS002G012082E2AtanP5_exact hBridge19
def q11EdgeS002G012082E2AtanSeries : QI := ⟨((-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529 : Rat) / (45045 * 2 ^ 520)), ((-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G012082E2AtanShifted : QI := ⟨((5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G012082E2AtanPositive : QI := ⟨((3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G012082E2AtanValue : QI := ⟨((1297938069991 : Rat) / 1099511627776), ((1297938069993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_38223a566db7a661 : q11EdgeS002G012082E2AtanSeries.lo = N3.frac (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cd7c010d8c915c9 : q11EdgeS002G012082E2AtanSeries.hi = N3.frac (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanSeries_exact : atser q11EdgeS002G012082E2AtanRatio = q11EdgeS002G012082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G012082E2AtanRatio q11EdgeS002G012082E2AtanDown q11EdgeS002G012082E2AtanUp q11EdgeS002G012082E2AtanH0 q11EdgeS002G012082E2AtanP6 q11EdgeS002G012082E2AtanSeries
    q11EdgeS002G012082E2AtanDown_exact q11EdgeS002G012082E2AtanUp_exact q11EdgeS002G012082E2AtanH0_exact q11EdgeS002G012082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2AtanDown = N3.frac (-80759946401) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G012082E2AtanUp = N3.frac (-2523748325) (34359738368) := rfl
  have hBridge6 : q11EdgeS002G012082E2AtanH0 = N3.frac (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fc857243ccef3d36
  have hBridge7 : q11EdgeS002G012082E2AtanP6 = N3.frac (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_9a296e38d9e43910
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-80759946401 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80759946400 rfl
  have hBridge11 : q11EdgeS002G012082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-80759946401 : Int) * (8931457098232290213445238952728946682910967754953111206379769185465291584192560903086759199027851695703999272568792135592453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-721303996536070749485314347371027106793076498545052563295422608668928376585227597396214828366282994251231943213998642455756828660111653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) = N3.frac (-721303996536070749485314347371027106793076498545052563295422608668928376585227597396214828366282994251231943213998642455756828660111653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G012082E2AtanDown) = N3.frac (80759946401) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-80759946401) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (80759946401 : Int) * (76975454958793750428989753942452501567414275440957654685590622527881042494596933701563431497389433954301658034946230701134414716801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) = N3.frac (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat)) = N3.frac (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-721303996536070749485314347371027106793076498545052563295422608668928376585227597396214828366282994251231943213998642455756828660111653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) - (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat))) = N3.frac (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-721303996536070749485314347371027106793076498545052563295422608668928376585227597396214828366282994251231943213998642455756828660111653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6216533616664772948258983284970642465072745372773990832518965182379896119967651697837213257630805857573131386287688576340595982425354354183201 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11336039327647779121278236204099824768552266168391819103198319674510566522991541675593692010251524113152785557436491990693135627295363099610801708618781927904599 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) + (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat))) = N3.frac (-11336039327647779121278236204099824768552266168391819103198319674510566522991541675593692010251524113152785557436491990693135627295363099610801708618781927904599) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2523748325 : Int) * 1099511627776 - (-80759946401 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G012082E2AtanUp - q11EdgeS002G012082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-11336039327647779121278236204099824768552266168391819103198319674510566522991541675593692010251524113152785557436491990693135627295363099610801708618781927904599 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) + (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G012082E2AtanUp - q11EdgeS002G012082E2AtanDown)) = N3.frac (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G012082E2AtanSeries.lo = N3.frac (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38223a566db7a661
  have hBridge53 : q11EdgeS002G012082E2AtanSeries.hi = N3.frac (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cd7c010d8c915c9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) - (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat))) = q11EdgeS002G012082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G012082E2AtanDown * q11EdgeS002G012082E2AtanH0) + (((-q11EdgeS002G012082E2AtanDown) * q11EdgeS002G012082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G012082E2AtanUp - q11EdgeS002G012082E2AtanDown)) = q11EdgeS002G012082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5061ec73a7f449ab : q11EdgeS002G012082E2AtanShifted.lo = N3.frac (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_da4fc3e00a5e78f9 : q11EdgeS002G012082E2AtanShifted.hi = N3.frac (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanShifted_exact : atanS q11EdgeS002G012082E2AtanReduced = q11EdgeS002G012082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G012082E2AtanReduced q11EdgeS002G012082E2AtanRatio q11EdgeS002G012082E2AtanIndex q11EdgeS002G012082E2AtanSeries q11EdgeS002G012082E2AtanShifted
    q11EdgeS002G012082E2AtanIndex_exact q11EdgeS002G012082E2AtanRatio_exact q11EdgeS002G012082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G012082E2AtanSeries.lo = N3.frac (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_38223a566db7a661
  have hBridge9 : q11EdgeS002G012082E2AtanSeries.hi = N3.frac (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cd7c010d8c915c9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11336039327647822201856199690976356203306431014944102057323752998267035879420255568273803386077790125040660938921084972493642600977197139940959916324456417487529 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G012082E2AtanSeries.lo) = N3.frac (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-11336039327507159957829252334037240721336232992149373499861976049020115797745216805618555667893204924740290561595597586580771865967037645546328167807160086926679 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G012082E2AtanSeries.hi) = N3.frac (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G012082E2AtanShifted.lo = N3.frac (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5061ec73a7f449ab
  have hBridge21 : q11EdgeS002G012082E2AtanShifted.hi = N3.frac (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4fc3e00a5e78f9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G012082E2AtanSeries.lo) = q11EdgeS002G012082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G012082E2AtanSeries.hi) = q11EdgeS002G012082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G012082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c85244c801f1c5bd : q11EdgeS002G012082E2AtanPositive.lo = N3.frac (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8788fea43a33ff4f : q11EdgeS002G012082E2AtanPositive.hi = N3.frac (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G012082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G012082E2AtanPositive_exact : atanP q11EdgeS002G012082E2AtanMagnitude = q11EdgeS002G012082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G012082E2AtanMagnitude q11EdgeS002G012082E2AtanReduced q11EdgeS002G012082E2AtanShifted q11EdgeS002G012082E2AtanPositive
    q11EdgeS002G012082E2AtanReduced_exact q11EdgeS002G012082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2AtanMagnitude = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (1 : Int) * 203426098675000000000 < (494425894498868332001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 290999795823868332000 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G012082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G012082E2AtanShifted.lo = N3.frac (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5061ec73a7f449ab
  have hBridge24 : q11EdgeS002G012082E2AtanShifted.hi = N3.frac (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_da4fc3e00a5e78f9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1151077894436581221037851605798523719827687704913374225502682613930801928493604523172927558018715091877624573554791602587955845329602460734159255259668197726956101597757907781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082E2AtanShifted.hi) = N3.frac (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5755389472169491508232856226716063810618018651945140395911914675088961646160828328954127334529776659040384532466618821872336629145926224834376901022536473876563774194368663463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082E2AtanShifted.lo) = N3.frac (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G012082E2AtanPositive.lo = N3.frac (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85244c801f1c5bd
  have hBridge46 : q11EdgeS002G012082E2AtanPositive.hi = N3.frac (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8788fea43a33ff4f
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G012082E2AtanShifted.hi) = q11EdgeS002G012082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G012082E2AtanShifted.lo) = q11EdgeS002G012082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G012082E2AtanValue_exact : atanI q11EdgeS002G012082E2AtanArgument = q11EdgeS002G012082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G012082E2AtanArgument q11EdgeS002G012082E2AtanMagnitude q11EdgeS002G012082E2AtanPositive q11EdgeS002G012082E2AtanValue
    q11EdgeS002G012082E2AtanMagnitude_exact q11EdgeS002G012082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2AtanArgument = N3.frac (494425894498868332001) (203426098675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (203426098675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203426098674999999999 rfl
  have hInt7 : (0 : Int) * 203426098675000000000 ≤ (494425894498868332001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494425894498868332001 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G012082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G012082E2AtanPositive.lo = N3.frac (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85244c801f1c5bd
  have hBridge10 : q11EdgeS002G012082E2AtanPositive.hi = N3.frac (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8788fea43a33ff4f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1297938069991 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1304752926517438676887618841164568675748474965218213045454799650072476121848406919279330355110806408970501306470542267034944308499808612108753145508289524154081172486331826176 rfl
  have hInt13 : (3481196701255518164956742119774555971558198857873011086074873851403721502343335807348793631521262378419710791644779016294089997762343958347261499136054791101740882348671294651 : Int) * 1099511627776 < ((1297938069991 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1644244672136195533807263756707415400483497854061984023390697543445330815332564387215007671065600646206732507259976600937259517922379538492990524996979314245918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G012082E2AtanPositive.lo) = N3.frac (1297938069991) 1099511627776 := root129_rdn_cert (1297938069991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1297938069993 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6528282055872772006037851689277498590366265276331145729477080113273187171120188632483564880578283745075250137750281340068737995818600186207774636588354900605000089241839992831 rfl
  have hInt17 : (17405983506291005421813837341115675501578786226933585763881666972065660434745010753492423786599634975108650744185644448917323431657068842272031966616633174031964737300409069657 : Int) * 1099511627776 ≤ (1297938069993 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 8216705937395399047436561300082421790793598820069839614750405854315847514784667899988125250303751530810918930902312999792281136292340566800943715937989291394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G012082E2AtanPositive.hi) = N3.frac (1297938069993) 1099511627776 := root129_rup_cert (1297938069993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G012082E2AtanValue.lo = N3.frac (1297938069991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G012082E2AtanValue.hi = N3.frac (1297938069993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1297938069991 : Int) * 1099511627776 = (1297938069991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G012082E2AtanPositive.lo) = q11EdgeS002G012082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1297938069993 : Int) * 1099511627776 = (1297938069993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G012082E2AtanPositive.hi) = q11EdgeS002G012082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G012082E2 : EV := ⟨⟨((-296119351373 : Rat) / 549755813888), ((-592238702705 : Rat) / 1099511627776)⟩, ⟨((-939361418681 : Rat) / 1099511627776), ((-1878722837159 : Rat) / 2199023255552)⟩, ⟨((1297938069991 : Rat) / 1099511627776), ((1297938069993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G012082E2AtU_exact : edge q11EdgeS002G012082E2U q11EdgeS002G012082Y = q11EdgeS002G012082E2 := by
  refine q11Edge082_exact q11EdgeS002G012082E2U q11EdgeS002G012082Y q11EdgeS002G012082E2LogArgument q11EdgeS002G012082E2AtanArgument q11EdgeS002G012082E2LogValue q11EdgeS002G012082E2AtanValue q11EdgeS002G012082E2
    q11EdgeS002G012082E2LogArgument_exact q11EdgeS002G012082E2AtanArgument_exact q11EdgeS002G012082E2LogValue_exact q11EdgeS002G012082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G012082E2U = N3.frac (494425894498868332001) (1256312950191206245000) := rfl
  have hBridge5 : q11EdgeS002G012082Y = N3.frac (40685219735000000) (251262590038241249) := rfl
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
  have hInt17 : 0 < (1256312950191206245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256312950191206244999 rfl
  have hInt18 : (0 : Int) * 1256312950191206245000 ≤ (494425894498868332001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 494425894498868332001 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G012082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251262590038241249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251262590038241248 rfl
  have hInt22 : (0 : Int) * 251262590038241249 ≤ (40685219735000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 40685219735000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G012082E2LogValue.lo = N3.frac (-939361418681) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G012082E2LogValue.hi = N3.frac (-1878722837159) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-939361418681 : Int) * (1099511627776 : Int) = (-939361418681 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) = N3.frac (-939361418681) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1878722837159 : Int) * (2199023255552 : Int) = (-1878722837159 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) = N3.frac (-1878722837159) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G012082E2AtanValue.lo = N3.frac (1297938069991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G012082E2AtanValue.hi = N3.frac (1297938069993) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-939361418681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2038873046457 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2038873046457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (106256207450830922221606666240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (494425894498868332001 : Int) * (-2038873046457 : Int) * (106256207450830922221606666240000 : Int) = (-77543971520318073338907767136189 : Int) * 1256312950191206245000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) - (1 : Rat))) = N3.frac (-77543971520318073338907767136189) (106256207450830922221606666240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40685219735000000 : Int) * (1297938069991 : Int) * (4316658427690006215252770816 : Int) = (825107743437588194881015625 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.lo) = N3.frac (825107743437588194881015625) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (106256207450830922221606666240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1381330696860801988880886661120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-77543971520318073338907767136189 : Int) * 4316658427690006215252770816 + (825107743437588194881015625 : Int) * 106256207450830922221606666240000) * (1381330696860801988880886661120000 : Int) = (-744037151864106731043875972770457 : Int) * 106256207450830922221606666240000 * 4316658427690006215252770816 := rfl
  have hBridge57 : ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.lo)) = N3.frac (-744037151864106731043875972770457) (1381330696860801988880886661120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1878722837159 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4077746092711 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4077746092711) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1256312950191206245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (494425894498868332001 : Int) * (-4077746092711 : Int) * (2762661393721603977761773322240000 : Int) = (-2016143259427901450228331674144711 : Int) * 1256312950191206245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) - (1 : Rat))) = N3.frac (-2016143259427901450228331674144711) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251262590038241249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (40685219735000000 : Int) * (1297938069993 : Int) * (4316658427690006215252770816 : Int) = (825107743438859607997734375 : Int) * 251262590038241249 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.hi) = N3.frac (825107743438859607997734375) (4316658427690006215252770816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4316658427690006215252770816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2762661393721603977761773322240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2016143259427901450228331674144711 : Int) * 4316658427690006215252770816 + (825107743438859607997734375 : Int) * 2762661393721603977761773322240000) * (2762661393721603977761773322240000 : Int) = (-1488074303627031301109781674144711 : Int) * 2762661393721603977761773322240000 * 4316658427690006215252770816 := rfl
  have hBridge77 : ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.hi)) = N3.frac (-1488074303627031301109781674144711) (2762661393721603977761773322240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1381330696860801988880886661120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-592238702746 : Int) * 1381330696860801988880886661120000 ≤ (-744037151864106731043875972770457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 146639833742729998863486962106368 rfl
  have hInt80 : (-744037151864106731043875972770457 : Int) * 1099511627776 < ((-592238702746 : Int)+1) * 1381330696860801988880886661120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1234690863118071990017399699013631 rfl
  have hBridge81 : (rdn ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.lo))) = N3.frac (-592238702746) 1099511627776 := root129_rdn_cert (-592238702746 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2762661393721603977761773322240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-592238702705 : Int)-1) * 2762661393721603977761773322240000 < (-1488074303627031301109781674144711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1037786437402662066631693790347263 rfl
  have hInt84 : (-1488074303627031301109781674144711 : Int) * 1099511627776 ≤ (-592238702705 : Int) * 2762661393721603977761773322240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1724874956318941911130079531892736 rfl
  have hBridge85 : (rup ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.hi))) = N3.frac (-592238702705) 1099511627776 := root129_rup_cert (-592238702705 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G012082E2.g.lo = N3.frac (-296119351373) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-592238702746 : Int) * 549755813888 = (-296119351373 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.lo))) = q11EdgeS002G012082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G012082E2.g.hi = N3.frac (-592238702705) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-592238702705 : Int) * 1099511627776 = (-592238702705 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G012082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G012082Y * q11EdgeS002G012082E2AtanValue.hi))) = q11EdgeS002G012082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G012082E2.l.lo = N3.frac (-939361418681) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-939361418681 : Int) * 1099511627776 = (-939361418681 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.lo) = q11EdgeS002G012082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G012082E2.l.hi = N3.frac (-1878722837159) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1878722837159 : Int) * 2199023255552 = (-1878722837159 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G012082E2LogValue.hi) = q11EdgeS002G012082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G012082E2.a.lo = N3.frac (1297938069991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1297938069991 : Int) * 1099511627776 = (1297938069991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G012082E2AtanValue.lo = q11EdgeS002G012082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G012082E2.a.hi = N3.frac (1297938069993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1297938069993 : Int) * 1099511627776 = (1297938069993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G012082E2AtanValue.hi = q11EdgeS002G012082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G012082E2_exact : edge (q11EdgeS002G012082X - 2) q11EdgeS002G012082Y = q11EdgeS002G012082E2 := by
  rw [q11EdgeS002G012082E2U_exact]
  exact q11EdgeS002G012082E2AtU_exact

end Li2Lean.P0.Q11Data
end
