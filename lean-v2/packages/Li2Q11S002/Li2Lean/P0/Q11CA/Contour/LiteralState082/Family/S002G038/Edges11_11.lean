/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G038.Coordinates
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
def q11EdgeS002G038082F02U : Rat := ((6157397975763116798309 : Rat) / 1260383001005667205000)
def q11EdgeS002G038082F02LogArgument : Rat := ((37981611701399002519950612296411378985259481 : Rat) / 1588565309224051698690396527212512025000000)
def q11EdgeS002G038082F02AtanArgument : Rat := ((6157397975763116798309 : Rat) / 260886698525000000000)
theorem q11EdgeS002G038082F02U_exact : q11EdgeS002G038082X + frequencyEdge 2 = q11EdgeS002G038082F02U := by
  have hBridge1 : q11EdgeS002G038082X = N3.frac (3006440473248948785809) (1260383001005667205000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006440473248948785809 : Int) * 2 + (5 : Int) * 1260383001005667205000) * (1260383001005667205000 : Int) = (6157397975763116798309 : Int) * 1260383001005667205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G038082X + frequencyEdge 2) = N3.frac (6157397975763116798309) (1260383001005667205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G038082F02U = N3.frac (6157397975763116798309) (1260383001005667205000) := rfl
  have hInt9 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6157397975763116798309 : Int) * 1260383001005667205000 = (6157397975763116798309 : Int) * 1260383001005667205000 := rfl
  have hBridge12 : (q11EdgeS002G038082X + frequencyEdge 2) = q11EdgeS002G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G038082F02LogArgument_exact : q11EdgeS002G038082F02U ^ 2 + q11EdgeS002G038082Y ^ 2 = q11EdgeS002G038082F02LogArgument := by
  have hBridge1 : q11EdgeS002G038082F02U = N3.frac (6157397975763116798309) (1260383001005667205000) := rfl
  have hInt2 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6157397975763116798309 : Int) * (6157397975763116798309 : Int) * (1588565309224051698690396527212512025000000 : Int) = (37913549831931728282774987296411378985259481 : Int) * 1260383001005667205000 * 1260383001005667205000 := rfl
  have hBridge6 : (q11EdgeS002G038082F02U * q11EdgeS002G038082F02U) = N3.frac (37913549831931728282774987296411378985259481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02U ^ 2) = (q11EdgeS002G038082F02U * q11EdgeS002G038082F02U) := pow_two q11EdgeS002G038082F02U
  have hBridge8 : (q11EdgeS002G038082F02U ^ 2) = N3.frac (37913549831931728282774987296411378985259481) (1588565309224051698690396527212512025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt10 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52177339705000000 : Int) * (52177339705000000 : Int) * (63542612368962067947615861088500481 : Int) = (2722474778690969487025000000000000 : Int) * 252076600201133441 * 252076600201133441 := rfl
  have hBridge14 : (q11EdgeS002G038082Y * q11EdgeS002G038082Y) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G038082Y ^ 2) = (q11EdgeS002G038082Y * q11EdgeS002G038082Y) := pow_two q11EdgeS002G038082Y
  have hBridge16 : (q11EdgeS002G038082Y ^ 2) = N3.frac (2722474778690969487025000000000000) (63542612368962067947615861088500481) := hBridge15.trans hBridge14
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63542612368962067947615861088500481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((37913549831931728282774987296411378985259481 : Int) * 63542612368962067947615861088500481 + (2722474778690969487025000000000000 : Int) * 1588565309224051698690396527212512025000000) * (1588565309224051698690396527212512025000000 : Int) = (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 * 63542612368962067947615861088500481 := rfl
  have hBridge21 : ((q11EdgeS002G038082F02U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G038082F02LogArgument = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := rfl
  have hInt23 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 = (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 := rfl
  have hBridge26 : ((q11EdgeS002G038082F02U ^ 2) + (q11EdgeS002G038082Y ^ 2)) = q11EdgeS002G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G038082F02AtanArgument_exact : q11EdgeS002G038082F02U / q11EdgeS002G038082Y = q11EdgeS002G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS002G038082F02U = N3.frac (6157397975763116798309) (1260383001005667205000) := rfl
  have hBridge2 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
  have hInt3 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (52177339705000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6157397975763116798309 : Int) * 252076600201133441 * (260886698525000000000 : Int) = (6157397975763116798309 : Int) * 1260383001005667205000 * (52177339705000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G038082F02U / q11EdgeS002G038082Y) = N3.frac (6157397975763116798309) (260886698525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G038082F02AtanArgument = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hInt10 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6157397975763116798309 : Int) * 260886698525000000000 = (6157397975763116798309 : Int) * 260886698525000000000 := rfl
  have hBridge13 : (q11EdgeS002G038082F02U / q11EdgeS002G038082Y) = q11EdgeS002G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G038082F02LogK : Int := 5
def q11EdgeS002G038082F02LogDown : Rat := ((821520042819 : Rat) / 1099511627776)
def q11EdgeS002G038082F02LogUp : Rat := ((205380010705 : Rat) / 274877906944)
def q11EdgeS002G038082F02LogY : Rat := ((-277991584957 : Rat) / 1921031670595)
theorem q11EdgeS002G038082F02LogK_exact : logRed q11EdgeS002G038082F02LogArgument = q11EdgeS002G038082F02LogK := by
  have hBridge1 : q11EdgeS002G038082F02LogArgument = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := rfl
  have hInt2 : (1588565309224051698690396527212512025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-168003056796324845421653422739347633421079 : Int) * 37981611701399002519950612296411378985259481 + (4016848933332781937761244557459326668735542 : Int) * 1588565309224051698690396527212512025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G038082F02LogArgument.num = (37981611701399002519950612296411378985259481 : Int) ∧ q11EdgeS002G038082F02LogArgument.den = (1588565309224051698690396527212512025000000 : Nat) := N3.canonical hInt2 (-168003056796324845421653422739347633421079) (4016848933332781937761244557459326668735542) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37981611701399002519950612296411378985259481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37981611701399002519950612296411378985259481 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37981611701399002519950612296411378985259481 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1588565309224051698690396527212512025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1588565309224051698690396527212512025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1588565309224051698690396527212512025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25417044947584827179046344435400192400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37981611701399002519950612296411378985259481 : Int) * 1 * (25417044947584827179046344435400192400000000 : Int) = (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G038082F02LogArgument / pow2z (4 : Int)) = N3.frac (37981611701399002519950612296411378985259481) (25417044947584827179046344435400192400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25417044947584827179046344435400192400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25417044947584827179046344435400192399999999 rfl
  have hInt41 : (4 : Int) * 25417044947584827179046344435400192400000000 < (37981611701399002519950612296411378985259481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12276655313857698843666459147633367355778442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G038082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G038082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37981611701399002519950612296411378985259481 : Int) - (Nat.log2 1588565309224051698690396527212512025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G038082F02LogArgument (4) he hBridge42
theorem q11EdgeS002G038082F02LogDown_exact : rdn (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK) = q11EdgeS002G038082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogArgument = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37981611701399002519950612296411378985259481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK) = N3.frac (37981611701399002519950612296411378985259481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50834089895169654358092688870800384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (821520042819 : Int) * 50834089895169654358092688870800384800000000 ≤ (37981611701399002519950612296411378985259481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16516447643887920844379831713814312846944256 rfl
  have hInt18 : (37981611701399002519950612296411378985259481 : Int) * 1099511627776 < ((821520042819 : Int)+1) * 50834089895169654358092688870800384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34317642251281733513712857156986071953055743 rfl
  have hBridge19 : (rdn (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK)) = N3.frac (821520042819) 1099511627776 := root129_rdn_cert (821520042819 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F02LogDown = N3.frac (821520042819) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821520042819 : Int) * 1099511627776 = (821520042819 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK)) = q11EdgeS002G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F02LogUp_exact : rup (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK) = q11EdgeS002G038082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS002G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogArgument = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := rfl
  have hInt10 : (1588565309224051698690396527212512025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50834089895169654358092688870800384800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37981611701399002519950612296411378985259481 : Int) * 1 * (50834089895169654358092688870800384800000000 : Int) = (37981611701399002519950612296411378985259481 : Int) * 1588565309224051698690396527212512025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK) = N3.frac (37981611701399002519950612296411378985259481) (50834089895169654358092688870800384800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50834089895169654358092688870800384800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((821520042820 : Int)-1) * 50834089895169654358092688870800384800000000 < (37981611701399002519950612296411378985259481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16516447643887920844379831713814312846944255 rfl
  have hInt18 : (37981611701399002519950612296411378985259481 : Int) * 1099511627776 ≤ (821520042820 : Int) * 50834089895169654358092688870800384800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34317642251281733513712857156986071953055744 rfl
  have hBridge19 : (rup (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK)) = N3.frac (821520042820) 1099511627776 := root129_rup_cert (821520042820 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G038082F02LogUp = N3.frac (205380010705) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (821520042820 : Int) * 274877906944 = (205380010705 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G038082F02LogArgument / pow2z q11EdgeS002G038082F02LogK)) = q11EdgeS002G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G038082F02LogY_exact : logCoordinate q11EdgeS002G038082F02LogDown = q11EdgeS002G038082F02LogY := by
  have hBridge1 : q11EdgeS002G038082F02LogDown = N3.frac (821520042819) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((821520042819 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-277991584957 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G038082F02LogDown - (1 : Rat)) = N3.frac (-277991584957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((821520042819 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1921031670595 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G038082F02LogDown + (1 : Rat)) = N3.frac (1921031670595) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-277991584957 : Int) * 1099511627776 * (1921031670595 : Int) = (-277991584957 : Int) * 1099511627776 * (1921031670595 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G038082F02LogDown - (1 : Rat)) / (q11EdgeS002G038082F02LogDown + (1 : Rat))) = N3.frac (-277991584957) (1921031670595) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G038082F02LogDown = ((q11EdgeS002G038082F02LogDown - (1 : Rat)) / (q11EdgeS002G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G038082F02LogDown = N3.frac (-277991584957) (1921031670595) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt23 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-277991584957 : Int) * 1921031670595 = (-277991584957 : Int) * 1921031670595 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G038082F02LogDown = q11EdgeS002G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G038082F02LogH0 : Rat := ((477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612 : Rat) / 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125)
def q11EdgeS002G038082F02LogH1 : Rat := ((43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063 : Rat) / 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125)
def q11EdgeS002G038082F02LogH2 : Rat := ((7071708651473751016716265259879230464798285076174325598122170200002693004512 : Rat) / 34828950128932990895909444716897448442379455708416739621548699800174027078125)
def q11EdgeS002G038082F02LogH3 : Rat := ((1370594667446813507125537169914700513819988705557663 : Rat) / 9437812257065699879538529865558539825224797399533125)
def q11EdgeS002G038082F02LogH4 : Rat := ((41289503365481327002420916 : Rat) / 365345905263472642177748475)
def q11EdgeS002G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F02LogP1 : Rat := ((77279321306904948691849 : Rat) / 3690362679429016587654025)
def q11EdgeS002G038082F02LogP2 : Rat := ((5972093501655853187082505440604467216359038801 : Rat) / 13618776705722510648684747280748253716053098700625)
def q11EdgeS002G038082F02LogP3 : Rat := ((461519332589341759682036444733010031635262016935069712721671983433049 : Rat) / 50258225294275600138397467123950142052495607082852438126332900144551265625)
def q11EdgeS002G038082F02LogP4 : Rat := ((35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601 : Rat) / 185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625)
def q11EdgeS002G038082F02LogP5 : Rat := ((2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249 : Rat) / 684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625)
def q11EdgeS002G038082F02LogP6 : Rat := ((213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401 : Rat) / 2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625)
theorem q11EdgeS002G038082F02LogH6_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 6 0 = q11EdgeS002G038082F02LogH6 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G038082F02LogH5_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 5 1 = q11EdgeS002G038082F02LogH5 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3690362679429016587654025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH6)) = q11EdgeS002G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 5 0 q11EdgeS002G038082F02LogH6 q11EdgeS002G038082F02LogH5 q11EdgeS002G038082F02LogH6_exact hBridge32
theorem q11EdgeS002G038082F02LogH4_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 4 2 = q11EdgeS002G038082F02LogH4 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH4 = N3.frac (41289503365481327002420916) (365345905263472642177748475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40593989473719182464194275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (1 : Int) * (40593989473719182464194275 : Int) = (77279321306904948691849 : Int) * 3690362679429016587654025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH5) = N3.frac (77279321306904948691849) (40593989473719182464194275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40593989473719182464194275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (365345905263472642177748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40593989473719182464194275 + (77279321306904948691849 : Int) * 9) * (365345905263472642177748475 : Int) = (41289503365481327002420916 : Int) * 9 * 40593989473719182464194275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH5)) = N3.frac (41289503365481327002420916) (365345905263472642177748475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (365345905263472642177748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (365345905263472642177748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41289503365481327002420916 : Int) * 365345905263472642177748475 = (41289503365481327002420916 : Int) * 365345905263472642177748475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH5)) = q11EdgeS002G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 4 1 q11EdgeS002G038082F02LogH5 q11EdgeS002G038082F02LogH4 q11EdgeS002G038082F02LogH5_exact hBridge32
theorem q11EdgeS002G038082F02LogH3_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 3 3 = q11EdgeS002G038082F02LogH3 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH3 = N3.frac (1370594667446813507125537169914700513819988705557663) (9437812257065699879538529865558539825224797399533125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH4 = N3.frac (41289503365481327002420916) (365345905263472642177748475) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (365345905263472642177748475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1348258893866528554219789980794077117889256771361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (41289503365481327002420916 : Int) * (1348258893866528554219789980794077117889256771361875 : Int) = (3190824797183564700821027017231913704390276313684 : Int) * 3690362679429016587654025 * 365345905263472642177748475 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH4) = N3.frac (3190824797183564700821027017231913704390276313684) (1348258893866528554219789980794077117889256771361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1348258893866528554219789980794077117889256771361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9437812257065699879538529865558539825224797399533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1348258893866528554219789980794077117889256771361875 + (3190824797183564700821027017231913704390276313684 : Int) * 7) * (9437812257065699879538529865558539825224797399533125 : Int) = (1370594667446813507125537169914700513819988705557663 : Int) * 7 * 1348258893866528554219789980794077117889256771361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH4)) = N3.frac (1370594667446813507125537169914700513819988705557663) (9437812257065699879538529865558539825224797399533125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9437812257065699879538529865558539825224797399533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9437812257065699879538529865558539825224797399533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1370594667446813507125537169914700513819988705557663 : Int) * 9437812257065699879538529865558539825224797399533125 = (1370594667446813507125537169914700513819988705557663 : Int) * 9437812257065699879538529865558539825224797399533125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH4)) = q11EdgeS002G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 3 2 q11EdgeS002G038082F02LogH4 q11EdgeS002G038082F02LogH3 q11EdgeS002G038082F02LogH4_exact hBridge32
theorem q11EdgeS002G038082F02LogH2_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 2 4 = q11EdgeS002G038082F02LogH2 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH2 = N3.frac (7071708651473751016716265259879230464798285076174325598122170200002693004512) (34828950128932990895909444716897448442379455708416739621548699800174027078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH3 = N3.frac (1370594667446813507125537169914700513819988705557663) (9437812257065699879538529865558539825224797399533125) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9437812257065699879538529865558539825224797399533125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (1370594667446813507125537169914700513819988705557663 : Int) * (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) = (105918625687152837534376316499740776322393934490977673812430239967887588887 : Int) * 3690362679429016587654025 * 9437812257065699879538529865558539825224797399533125 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH3) = N3.frac (105918625687152837534376316499740776322393934490977673812430239967887588887) (34828950128932990895909444716897448442379455708416739621548699800174027078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34828950128932990895909444716897448442379455708416739621548699800174027078125 + (105918625687152837534376316499740776322393934490977673812430239967887588887 : Int) * 5) * (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) = (7071708651473751016716265259879230464798285076174325598122170200002693004512 : Int) * 5 * 34828950128932990895909444716897448442379455708416739621548699800174027078125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH3)) = N3.frac (7071708651473751016716265259879230464798285076174325598122170200002693004512) (34828950128932990895909444716897448442379455708416739621548699800174027078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7071708651473751016716265259879230464798285076174325598122170200002693004512 : Int) * 34828950128932990895909444716897448442379455708416739621548699800174027078125 = (7071708651473751016716265259879230464798285076174325598122170200002693004512 : Int) * 34828950128932990895909444716897448442379455708416739621548699800174027078125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH3)) = q11EdgeS002G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 2 3 q11EdgeS002G038082F02LogH3 q11EdgeS002G038082F02LogH2 q11EdgeS002G038082F02LogH3_exact hBridge32
theorem q11EdgeS002G038082F02LogH1_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 1 5 = q11EdgeS002G038082F02LogH1 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH1 = N3.frac (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063) (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH2 = N3.frac (7071708651473751016716265259879230464798285076174325598122170200002693004512) (34828950128932990895909444716897448442379455708416739621548699800174027078125) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34828950128932990895909444716897448442379455708416739621548699800174027078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (7071708651473751016716265259879230464798285076174325598122170200002693004512 : Int) * (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) = (546496845066059508739148866903071159823698988512304389488486356395526847174338723463382277854622688 : Int) * 3690362679429016587654025 * 34828950128932990895909444716897448442379455708416739621548699800174027078125 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH2) = N3.frac (546496845066059508739148866903071159823698988512304389488486356395526847174338723463382277854622688) (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 + (546496845066059508739148866903071159823698988512304389488486356395526847174338723463382277854622688 : Int) * 3) * (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) = (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063 : Int) * 3 * 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH2)) = N3.frac (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063) (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063 : Int) * 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 = (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063 : Int) * 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH2)) = q11EdgeS002G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 1 4 q11EdgeS002G038082F02LogH2 q11EdgeS002G038082F02LogH1 q11EdgeS002G038082F02LogH2_exact hBridge32
theorem q11EdgeS002G038082F02LogH0_exact : hsum (q11EdgeS002G038082F02LogY ^ 2) 0 6 = q11EdgeS002G038082F02LogH0 := by
  have hBridge1 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt2 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge6 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge8 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G038082F02LogH0 = N3.frac (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612) (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G038082F02LogH1 = N3.frac (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063) (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125) := rfl
  have hInt19 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (77279321306904948691849 : Int) * (43390316084902307852071826987167273161920207136312836403719735106175106916437521652392244917569857063 : Int) * (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) = (3353174178333331433901132402241435122284326729979217961984196358572087032016236092775510185902198443611657745263235763179487 : Int) * 3690362679429016587654025 * 128531457719508745029998034360792606006289524443401596042693746249338740207789548786786587919145703125 := rfl
  have hBridge23 : ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH1) = N3.frac (3353174178333331433901132402241435122284326729979217961984196358572087032016236092775510185902198443611657745263235763179487) (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 + (3353174178333331433901132402241435122284326729979217961984196358572087032016236092775510185902198443611657745263235763179487 : Int) * 1) * (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) = (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612 : Int) * 1 * 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH1)) = N3.frac (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612) (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612 : Int) * 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 = (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612 : Int) * 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G038082F02LogY ^ 2) * q11EdgeS002G038082F02LogH1)) = q11EdgeS002G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 0 5 q11EdgeS002G038082F02LogH1 q11EdgeS002G038082F02LogH0 q11EdgeS002G038082F02LogH1_exact hBridge32
theorem q11EdgeS002G038082F02LogP0_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F02LogP0 := by
  have hBridge1 : q11EdgeS002G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G038082F02LogP1_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F02LogP1 := by
  have hBridge1 : q11EdgeS002G038082F02LogP1 = N3.frac (77279321306904948691849) (3690362679429016587654025) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (77279321306904948691849 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP0 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77279321306904948691849 : Int) * 3690362679429016587654025 = (77279321306904948691849 : Int) * 3690362679429016587654025 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP0 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 0 q11EdgeS002G038082F02LogP0 q11EdgeS002G038082F02LogP1 q11EdgeS002G038082F02LogP0_exact hBridge19
theorem q11EdgeS002G038082F02LogP2_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F02LogP2 := by
  have hBridge1 : q11EdgeS002G038082F02LogP2 = N3.frac (5972093501655853187082505440604467216359038801) (13618776705722510648684747280748253716053098700625) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP1 = N3.frac (77279321306904948691849) (3690362679429016587654025) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13618776705722510648684747280748253716053098700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77279321306904948691849 : Int) * (77279321306904948691849 : Int) * (13618776705722510648684747280748253716053098700625 : Int) = (5972093501655853187082505440604467216359038801 : Int) * 3690362679429016587654025 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP1 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (5972093501655853187082505440604467216359038801) (13618776705722510648684747280748253716053098700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13618776705722510648684747280748253716053098700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13618776705722510648684747280748253716053098700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5972093501655853187082505440604467216359038801 : Int) * 13618776705722510648684747280748253716053098700625 = (5972093501655853187082505440604467216359038801 : Int) * 13618776705722510648684747280748253716053098700625 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP1 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 1 q11EdgeS002G038082F02LogP1 q11EdgeS002G038082F02LogP2 q11EdgeS002G038082F02LogP1_exact hBridge19
theorem q11EdgeS002G038082F02LogP3_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F02LogP3 := by
  have hBridge1 : q11EdgeS002G038082F02LogP3 = N3.frac (461519332589341759682036444733010031635262016935069712721671983433049) (50258225294275600138397467123950142052495607082852438126332900144551265625) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP2 = N3.frac (5972093501655853187082505440604467216359038801) (13618776705722510648684747280748253716053098700625) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (13618776705722510648684747280748253716053098700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (50258225294275600138397467123950142052495607082852438126332900144551265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5972093501655853187082505440604467216359038801 : Int) * (77279321306904948691849 : Int) * (50258225294275600138397467123950142052495607082852438126332900144551265625 : Int) = (461519332589341759682036444733010031635262016935069712721671983433049 : Int) * 13618776705722510648684747280748253716053098700625 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP2 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (461519332589341759682036444733010031635262016935069712721671983433049) (50258225294275600138397467123950142052495607082852438126332900144551265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (50258225294275600138397467123950142052495607082852438126332900144551265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (50258225294275600138397467123950142052495607082852438126332900144551265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (461519332589341759682036444733010031635262016935069712721671983433049 : Int) * 50258225294275600138397467123950142052495607082852438126332900144551265625 = (461519332589341759682036444733010031635262016935069712721671983433049 : Int) * 50258225294275600138397467123950142052495607082852438126332900144551265625 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP2 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 2 q11EdgeS002G038082F02LogP2 q11EdgeS002G038082F02LogP3 q11EdgeS002G038082F02LogP2_exact hBridge19
theorem q11EdgeS002G038082F02LogP4_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F02LogP4 := by
  have hBridge1 : q11EdgeS002G038082F02LogP4 = N3.frac (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601) (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP3 = N3.frac (461519332589341759682036444733010031635262016935069712721671983433049) (50258225294275600138397467123950142052495607082852438126332900144551265625) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (50258225294275600138397467123950142052495607082852438126332900144551265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (461519332589341759682036444733010031635262016935069712721671983433049 : Int) * (77279321306904948691849 : Int) * (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 : Int) = (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601 : Int) * 50258225294275600138397467123950142052495607082852438126332900144551265625 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP3 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601) (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601 : Int) * 185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 = (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601 : Int) * 185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP3 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 3 q11EdgeS002G038082F02LogP3 q11EdgeS002G038082F02LogP4 q11EdgeS002G038082F02LogP3_exact hBridge19
theorem q11EdgeS002G038082F02LogP5_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F02LogP5 := by
  have hBridge1 : q11EdgeS002G038082F02LogP5 = N3.frac (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249) (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP4 = N3.frac (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601) (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35665900792520070113801279188268440230108118220419390137452953578159999905081804892623517601 : Int) * (77279321306904948691849 : Int) * (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 : Int) = (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249 : Int) * 185471078960330079408366571949195679662755446527275030364637440475236277356117675017008063375390625 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP4 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249) (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249 : Int) * 684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 = (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249 : Int) * 684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP4 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 4 q11EdgeS002G038082F02LogP4 q11EdgeS002G038082F02LogP5 q11EdgeS002G038082F02LogP4_exact hBridge19
theorem q11EdgeS002G038082F02LogP6_exact : (q11EdgeS002G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F02LogP6 := by
  have hBridge1 : q11EdgeS002G038082F02LogP6 = N3.frac (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401) (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625) := rfl
  have hBridge2 : q11EdgeS002G038082F02LogP5 = N3.frac (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249) (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625) := rfl
  have hBridge3 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hInt4 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge8 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge10 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge9.trans hBridge8
  have hInt11 : (684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2756236607045354350043904289237569886484148196648510966632197872970371439583083518201977389484536807068677776734249 : Int) * (77279321306904948691849 : Int) * (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 : Int) = (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401 : Int) * 684455547908634415973813438950726306423062821271369284702475938548255153601242987951740642126615158250272859378386728515625 * 3690362679429016587654025 := rfl
  have hBridge15 : (q11EdgeS002G038082F02LogP5 * (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401) (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401 : Int) * 2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 = (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401 : Int) * 2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 := rfl
  have hBridge19 : (q11EdgeS002G038082F02LogP5 * (q11EdgeS002G038082F02LogY ^ 2)) = q11EdgeS002G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02LogY ^ 2) 5 q11EdgeS002G038082F02LogP5 q11EdgeS002G038082F02LogP6 q11EdgeS002G038082F02LogP5_exact hBridge19
def q11EdgeS002G038082F02LogPositive : QI := ⟨((1745073855927 : Rat) / 549755813888), ((436268463989 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082F02LogPositive_exact : logPos q11EdgeS002G038082F02LogArgument q11EdgeS002G038082F02LogK = q11EdgeS002G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G038082F02LogArgument q11EdgeS002G038082F02LogK q11EdgeS002G038082F02LogDown q11EdgeS002G038082F02LogUp q11EdgeS002G038082F02LogY q11EdgeS002G038082F02LogH0 q11EdgeS002G038082F02LogP6 q11EdgeS002G038082F02LogPositive
    q11EdgeS002G038082F02LogDown_exact q11EdgeS002G038082F02LogUp_exact q11EdgeS002G038082F02LogY_exact q11EdgeS002G038082F02LogH0_exact q11EdgeS002G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02LogDown = N3.frac (821520042819) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F02LogUp = N3.frac (205380010705) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G038082F02LogY = N3.frac (-277991584957) (1921031670595) := rfl
  have hBridge7 : q11EdgeS002G038082F02LogH0 = N3.frac (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612) (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125) := rfl
  have hBridge8 : q11EdgeS002G038082F02LogP6 = N3.frac (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401) (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (821520042819 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 821520042818 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1921031670595 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1921031670594 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-277991584957 : Int) * 1 < (0 : Int) * 1921031670595 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 277991584956 rfl
  have hBridge16 : q11EdgeS002G038082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G038082F02LogY) = N3.frac (277991584957) (1921031670595) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-277991584957) (1921031670595))
  have hInt18 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-277991584957 : Int) * (477680868879016981703753845595094765473466861871038132260800021772512908477677626743331775179646503111050749294485238624507612 : Int) * (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) = (-132791261843314826623944801773564246718583253461146880922164791733360971924451485512877050413090324806823629178036401024667225643591192684 : Int) * 1921031670595 * 474327694700683650269852713192853330351182535141058914298815825413940821445661390650556264993744304667439091549222002861328125 := rfl
  have hBridge22 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0) = N3.frac (-132791261843314826623944801773564246718583253461146880922164791733360971924451485512877050413090324806823629178036401024667225643591192684) (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-132791261843314826623944801773564246718583253461146880922164791733360971924451485512877050413090324806823629178036401024667225643591192684 : Int) * (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) = (-265582523686629653247889603547128493437166506922293761844329583466721943848902971025754100826180649613647258356072802049334451287182385368 : Int) * 1 * 911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) = N3.frac (-265582523686629653247889603547128493437166506922293761844329583466721943848902971025754100826180649613647258356072802049334451287182385368) (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4852313168305820767337390417793673738347850552878119693142393789630288026932983174009786365269201252204714756004521242576179758806899976927714433286571044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (277991584957 : Int) * (213000094353711454843639694450786613846500534162878296673266386555554645051975135795549852454269217651222789468798251095966950319865436401 : Int) * (4852313168305820767337390417793673738347850552878119693142393789630288026932983174009786365269201252204714756004521242576179758806899976927714433286571044921875 : Int) = (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 1921031670595 * 2525889209730163734129350921105173628027835816054795901719720335535673093452570557259738921274346608791971932338469954966848691048193393789306640625 := rfl
  have hBridge32 : ((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) = N3.frac (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757) (4852313168305820767337390417793673738347850552878119693142393789630288026932983174009786365269201252204714756004521242576179758806899976927714433286571044921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1921031670595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-277991584957 : Int) * (-277991584957 : Int) * (3690362679429016587654025 : Int) = (77279321306904948691849 : Int) * 1921031670595 * 1921031670595 := rfl
  have hBridge37 : (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) = N3.frac (77279321306904948691849) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G038082F02LogY ^ 2) = (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogY) := pow_two q11EdgeS002G038082F02LogY
  have hBridge39 : (q11EdgeS002G038082F02LogY ^ 2) = N3.frac (77279321306904948691849) (3690362679429016587654025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3690362679429016587654025 - (77279321306904948691849 : Int) * 1) * (3690362679429016587654025 : Int) = (3613083358122111638962176 : Int) * 1 * 3690362679429016587654025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2)) = N3.frac (3613083358122111638962176) (3690362679429016587654025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4852313168305820767337390417793673738347850552878119693142393789630288026932983174009786365269201252204714756004521242576179758806899976927714433286571044921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3690362679429016587654025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4750701619255240735400292491100868387466742352591924666506283432396457678187686206481264177934266819406590825899140378374210793090227139216935800012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3613083358122111638962176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 3690362679429016587654025 * (4750701619255240735400292491100868387466742352591924666506283432396457678187686206481264177934266819406590825899140378374210793090227139216935800012800000000000 : Int) = (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 4852313168305820767337390417793673738347850552878119693142393789630288026932983174009786365269201252204714756004521242576179758806899976927714433286571044921875 * (3613083358122111638962176 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))) = N3.frac (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757) (4750701619255240735400292491100868387466742352591924666506283432396457678187686206481264177934266819406590825899140378374210793090227139216935800012800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4750701619255240735400292491100868387466742352591924666506283432396457678187686206481264177934266819406590825899140378374210793090227139216935800012800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * (2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 : Int) = (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 1 * 4750701619255240735400292491100868387466742352591924666506283432396457678187686206481264177934266819406590825899140378374210793090227139216935800012800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2)))) = N3.frac (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757) (2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS002G038082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G038082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G038082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((205380010705 : Int) * 1099511627776 - (821520042819 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (821520042819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (821520042819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (821520042819 : Int) = (1 : Int) * 1099511627776 * (821520042819 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) / q11EdgeS002G038082F02LogDown) = N3.frac (1) (821520042819) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-265582523686629653247889603547128493437166506922293761844329583466721943848902971025754100826180649613647258356072802049334451287182385368 : Int) * 2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 - (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375) * (15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000 : Int) = (-4569389507725244193277718378672493959118166434174955459457251830429360184053418551028030555126337349593803935587628581340708279127315437520223582571446197857257 : Int) * 911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 * 2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) = N3.frac (-4569389507725244193277718378672493959118166434174955459457251830429360184053418551028030555126337349593803935587628581340708279127315437520223582571446197857257) (15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G038082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4569389507725244193277718378672493959118166434174955459457251830429360184053418551028030555126337349593803935587628581340708279127315437520223582571446197857257 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000) * (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Int) = (485977003299827292231093576048712397596411509582680446869325476418504504649144142757406276957267798546334791260678249083767608445294631405596272386457002327810610559071 : Int) * 15677315343542294426820965220632865678640249763553351399470735326908310338019364481388171787183080504041749725467163248634895617197749559415888140042240000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogK : Rat) * L2.lo)) = N3.frac (485977003299827292231093576048712397596411509582680446869325476418504504649144142757406276957267798546334791260678249083767608445294631405596272386457002327810610559071) (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-265582523686629653247889603547128493437166506922293761844329583466721943848902971025754100826180649613647258356072802049334451287182385368 : Int) * 2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 + (59212233825378793907429733271013368418587805799885662885297783168850871710222125643160208591069796176039824073549953920237514829909070788076471819757 : Int) * 911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375) * (11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000 : Int) = (-3263849647816887647701941642210301057100564265035426016356257914531021033017562174609356069026158997279773304331359216835606348128700172689588462977740549883189 : Int) * 911198523760329441166497880189460429619341603515815700112771098125166593624225504296129015606976138819557173939211090829229038089208984375 * 2375350809627620367700146245550434193733371176295962333253141716198228839093843103240632088967133409703295412949570189187105396545113569608467900006400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) = N3.frac (-3263849647816887647701941642210301057100564265035426016356257914531021033017562174609356069026158997279773304331359216835606348128700172689588462977740549883189) (11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (821520042819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3263849647816887647701941642210301057100564265035426016356257914531021033017562174609356069026158997279773304331359216835606348128700172689588462977740549883189 : Int) * 821520042819 + (1 : Int) * 11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000) * (78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000 : Int) = (-22846947534622797022286276444391060494134010135224181869680941351717965324754774370537211598659690952855010192885735217710063450943670903559634205119383849182323 : Int) * 11198082388244496019157832300452046913314464116823822428193382376363078812870974629562979847987914645744106946762259463310639726569821113868491528601600000000000 * 821520042819 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) / q11EdgeS002G038082F02LogDown)) = N3.frac (-22846947534622797022286276444391060494134010135224181869680941351717965324754774370537211598659690952855010192885735217710063450943670903559634205119383849182323) (78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G038082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-22846947534622797022286276444391060494134010135224181869680941351717965324754774370537211598659690952855010192885735217710063450943670903559634205119383849182323 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000) * (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Int) = (485977003307646479622683904823243582483378982563474230208331968692953077657931421600718091284264829614984622861717281704069408616836790322114546015690968888532015253409 : Int) * 78386576717711472134104826103164328393201248817766756997353676634541551690096822406940858935915402520208748627335816243174478085988747797079440700211200000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) / q11EdgeS002G038082F02LogDown)) + ((q11EdgeS002G038082F02LogK : Rat) * L2.hi)) = N3.frac (485977003307646479622683904823243582483378982563474230208331968692953077657931421600718091284264829614984622861717281704069408616836790322114546015690968888532015253409) (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3490147711854 : Int) * 153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 ≤ (485977003299827292231093576048712397596411509582680446869325476418504504649144142757406276957267798546334791260678249083767608445294631405596272386457002327810610559071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152027616516384490534208123371693306453835054343868132206160804450889224504952002579516075529493725563031695842444488431681423963328437456142097854065570048568612356096 rfl
  have hInt115 : (485977003299827292231093576048712397596411509582680446869325476418504504649144142757406276957267798546334791260678249083767608445294631405596272386457002327810610559071 : Int) * 1099511627776 < ((3490147711854 : Int)+1) * 153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071166135395728477715365111049522439136134753332565054295595225949743639768353684040289579716044984251016320320777668268728548368335585028684763534429951431387643903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogK : Rat) * L2.lo))) = N3.frac (3490147711854) 1099511627776 := root129_rdn_cert (3490147711854 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3490147711912 : Int)-1) * 153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 < (485977003307646479622683904823243582483378982563474230208331968692953077657931421600718091284264829614984622861717281704069408616836790322114546015690968888532015253409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22684462177969931078363666198968845032348779455925143671065064563146952987271116965186836514957950574628071825219171729917913306891906637821161778809590365390723088383 rfl
  have hInt119 : (485977003307646479622683904823243582483378982563474230208331968692953077657931421600718091284264829614984622861717281704069408616836790322114546015690968888532015253409 : Int) * 1099511627776 ≤ (3490147711912 : Int) * 153098782651780219011923488482742828892971189097200697260456399676838968144720356263556365109209770547282712162765266099950152511696773041170782617600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130414320473810287933559822283773983860622409641275553589391335113692015157449239298369528594251819972654640337546094370032239204804866403349620838790409634609276911616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) / q11EdgeS002G038082F02LogDown)) + ((q11EdgeS002G038082F02LogK : Rat) * L2.hi))) = N3.frac (3490147711912) 1099511627776 := root129_rup_cert (3490147711912 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G038082F02LogPositive.lo = N3.frac (1745073855927) (549755813888) := rfl
  have hBridge122 : q11EdgeS002G038082F02LogPositive.hi = N3.frac (436268463989) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3490147711854 : Int) * 549755813888 = (1745073855927 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogK : Rat) * L2.lo))) = q11EdgeS002G038082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3490147711912 : Int) * 137438953472 = (436268463989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G038082F02LogY * q11EdgeS002G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G038082F02LogY) * q11EdgeS002G038082F02LogP6) / ((1 : Rat) - (q11EdgeS002G038082F02LogY ^ 2))))) + ((q11EdgeS002G038082F02LogUp - q11EdgeS002G038082F02LogDown) / q11EdgeS002G038082F02LogDown)) + ((q11EdgeS002G038082F02LogK : Rat) * L2.hi))) = q11EdgeS002G038082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G038082F02LogValue : QI := ⟨((1745073855927 : Rat) / 549755813888), ((436268463989 : Rat) / 137438953472)⟩
theorem q11EdgeS002G038082F02LogValue_exact : logI q11EdgeS002G038082F02LogArgument = q11EdgeS002G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS002G038082F02LogArgument q11EdgeS002G038082F02LogK q11EdgeS002G038082F02LogPositive q11EdgeS002G038082F02LogValue q11EdgeS002G038082F02LogK_exact q11EdgeS002G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02LogArgument = N3.frac (37981611701399002519950612296411378985259481) (1588565309224051698690396527212512025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1588565309224051698690396527212512025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1588565309224051698690396527212512024999999 rfl
  have hInt7 : (0 : Int) * 1588565309224051698690396527212512025000000 < (37981611701399002519950612296411378985259481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37981611701399002519950612296411378985259480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F02LogPositive.lo = N3.frac (1745073855927) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G038082F02LogPositive.hi = N3.frac (436268463989) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G038082F02LogValue.lo = N3.frac (1745073855927) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G038082F02LogValue.hi = N3.frac (436268463989) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1745073855927 : Int) * 549755813888 = (1745073855927 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G038082F02LogPositive.lo = q11EdgeS002G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (436268463989 : Int) * 137438953472 = (436268463989 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G038082F02LogPositive.hi = q11EdgeS002G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G038082F02AtanMagnitude : Rat := ((6157397975763116798309 : Rat) / 260886698525000000000)
def q11EdgeS002G038082F02AtanReduced : Rat := ((260886698525000000000 : Rat) / 6157397975763116798309)
def q11EdgeS002G038082F02AtanRatio : Rat := ((260886698525000000000 : Rat) / 6157397975763116798309)
def q11EdgeS002G038082F02AtanDown : Rat := ((46585905229 : Rat) / 1099511627776)
def q11EdgeS002G038082F02AtanUp : Rat := ((23292952615 : Rat) / 549755813888)
def q11EdgeS002G038082F02AtanIndex : Nat := 0
theorem q11EdgeS002G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G038082F02AtanArgument = q11EdgeS002G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G038082F02AtanArgument = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (0 : Int) * 260886698525000000000 ≤ (6157397975763116798309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157397975763116798309 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G038082F02AtanMagnitude = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6157397975763116798309 : Int) * 260886698525000000000 = (6157397975763116798309 : Int) * 260886698525000000000 := rfl
  have hBridge11 : q11EdgeS002G038082F02AtanArgument = q11EdgeS002G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G038082F02AtanMagnitude = q11EdgeS002G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS002G038082F02AtanMagnitude = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt5 : (1 : Int) * 260886698525000000000 < (6157397975763116798309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5896511277238116798308 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (260886698525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 260886698525000000000 * (6157397975763116798309 : Int) = (260886698525000000000 : Int) * 1 * (6157397975763116798309 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G038082F02AtanMagnitude) = N3.frac (260886698525000000000) (6157397975763116798309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G038082F02AtanReduced = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hInt14 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (260886698525000000000 : Int) * 6157397975763116798309 = (260886698525000000000 : Int) * 6157397975763116798309 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G038082F02AtanMagnitude) = q11EdgeS002G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G038082F02AtanIndex_exact : atIdx q11EdgeS002G038082F02AtanReduced = q11EdgeS002G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS002G038082F02AtanReduced = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6157397975763116798309 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6157397975763116798308 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (260886698525000000000 : Int) * 8 < (1 : Int) * 6157397975763116798309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4070304387563116798308 rfl
  have hBridge13 : q11EdgeS002G038082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G038082F02AtanIndex]
theorem q11EdgeS002G038082F02AtanRatio_exact : (q11EdgeS002G038082F02AtanReduced - (q11EdgeS002G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G038082F02AtanReduced * ((q11EdgeS002G038082F02AtanIndex : Rat) / 4)) = q11EdgeS002G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS002G038082F02AtanReduced = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G038082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G038082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G038082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((260886698525000000000 : Int) * 1 - (0 : Int) * 6157397975763116798309) * (6157397975763116798309 : Int) = (260886698525000000000 : Int) * 6157397975763116798309 * 1 := rfl
  have hBridge16 : (q11EdgeS002G038082F02AtanReduced - ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (260886698525000000000) (6157397975763116798309) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (260886698525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6157397975763116798309 * 1 := rfl
  have hBridge22 : (q11EdgeS002G038082F02AtanReduced * ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G038082F02AtanReduced * ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (260886698525000000000 : Int) * 1 * (6157397975763116798309 : Int) = (260886698525000000000 : Int) * 6157397975763116798309 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F02AtanReduced - ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F02AtanReduced * ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (260886698525000000000) (6157397975763116798309) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G038082F02AtanRatio = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hInt35 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6157397975763116798309 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (260886698525000000000 : Int) * 6157397975763116798309 = (260886698525000000000 : Int) * 6157397975763116798309 := rfl
  have hBridge38 : ((q11EdgeS002G038082F02AtanReduced - ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G038082F02AtanReduced * ((q11EdgeS002G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G038082F02AtanDown_exact : rdn q11EdgeS002G038082F02AtanRatio = q11EdgeS002G038082F02AtanDown := by
  have hBridge1 : q11EdgeS002G038082F02AtanRatio = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hInt2 : 0 < (6157397975763116798309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46585905229 : Int) * 6157397975763116798309 ≤ (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4192330110719018542239 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 < ((46585905229 : Int)+1) * 6157397975763116798309 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1965067865044098256069 rfl
  have hBridge5 : (rdn q11EdgeS002G038082F02AtanRatio) = N3.frac (46585905229) 1099511627776 := root129_rdn_cert (46585905229 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46585905229 : Int) * 1099511627776 = (46585905229 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G038082F02AtanRatio) = q11EdgeS002G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G038082F02AtanUp_exact : rup q11EdgeS002G038082F02AtanRatio = q11EdgeS002G038082F02AtanUp := by
  have hBridge1 : q11EdgeS002G038082F02AtanRatio = N3.frac (260886698525000000000) (6157397975763116798309) := rfl
  have hInt2 : 0 < (6157397975763116798309 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46585905230 : Int)-1) * 6157397975763116798309 < (260886698525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4192330110719018542238 rfl
  have hInt4 : (260886698525000000000 : Int) * 1099511627776 ≤ (46585905230 : Int) * 6157397975763116798309 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1965067865044098256070 rfl
  have hBridge5 : (rup q11EdgeS002G038082F02AtanRatio) = N3.frac (46585905230) 1099511627776 := root129_rup_cert (46585905230 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G038082F02AtanUp = N3.frac (23292952615) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46585905230 : Int) * 549755813888 = (23292952615 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G038082F02AtanRatio) = q11EdgeS002G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G038082F02AtanH0 : Rat := ((8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G038082F02AtanH1 : Rat := ((2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G038082F02AtanH2 : Rat := ((1222857154503033357248251594175348458602016411200406490400900002063350883293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G038082F02AtanH3 : Rat := ((144486936456519107726693861013923447245144701976495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G038082F02AtanH4 : Rat := ((13278651796666872595885967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G038082F02AtanP1 : Rat := ((2170246566005369542441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G038082F02AtanP2 : Rat := ((4709970157258098818087171847198025700238481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G038082F02AtanP3 : Rat := ((10221796559777159320297584195828083005593498937235085267550872121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G038082F02AtanP4 : Rat := ((22183818882261880110561717449564525260341519607297298469556643636443754733980273187361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G038082F02AtanP5 : Rat := ((48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G038082F02AtanP6 : Rat := ((104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G038082F02AtanH6_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 6 0 = q11EdgeS002G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G038082F02AtanH5_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 5 1 = q11EdgeS002G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2170246566005369542441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH6)) = q11EdgeS002G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 5 0 q11EdgeS002G038082F02AtanH6 q11EdgeS002G038082F02AtanH5 q11EdgeS002G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b0eb669f261ca6de : q11EdgeS002G038082F02AtanH4 = N3.frac (13278651796666872595885967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanH4_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 4 2 = q11EdgeS002G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH4 = N3.frac (13278651796666872595885967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0eb669f261ca6de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2170246566005369542441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2170246566005369542441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH5) = N3.frac (-2170246566005369542441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2170246566005369542441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13278651796666872595885967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH5)) = N3.frac (13278651796666872595885967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13278651796666872595885967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13278651796666872595885967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH5)) = q11EdgeS002G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 4 1 q11EdgeS002G038082F02AtanH5 q11EdgeS002G038082F02AtanH4 q11EdgeS002G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b47734b7c1afd804 : q11EdgeS002G038082F02AtanH3 = N3.frac (144486936456519107726693861013923447245144701976495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanH3_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 3 3 = q11EdgeS002G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH3 = N3.frac (144486936456519107726693861013923447245144701976495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b47734b7c1afd804
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH4 = N3.frac (13278651796666872595885967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b0eb669f261ca6de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2170246566005369542441 : Int) * (13278651796666872595885967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28817948462897310781562489284081671541802825447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH4) = N3.frac (-28817948462897310781562489284081671541802825447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28817948462897310781562489284081671541802825447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144486936456519107726693861013923447245144701976495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH4)) = N3.frac (144486936456519107726693861013923447245144701976495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144486936456519107726693861013923447245144701976495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144486936456519107726693861013923447245144701976495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH4)) = q11EdgeS002G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 3 2 q11EdgeS002G038082F02AtanH4 q11EdgeS002G038082F02AtanH3 q11EdgeS002G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2db311e8e24955da : q11EdgeS002G038082F02AtanH2 = N3.frac (1222857154503033357248251594175348458602016411200406490400900002063350883293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanH2_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 2 4 = q11EdgeS002G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH2 = N3.frac (1222857154503033357248251594175348458602016411200406490400900002063350883293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db311e8e24955da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH3 = N3.frac (144486936456519107726693861013923447245144701976495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b47734b7c1afd804
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2170246566005369542441 : Int) * (144486936456519107726693861013923447245144701976495 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-313572277677396630594714767898814573285985866879489515474619086486924295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH3) = N3.frac (-313572277677396630594714767898814573285985866879489515474619086486924295) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-313572277677396630594714767898814573285985866879489515474619086486924295 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222857154503033357248251594175348458602016411200406490400900002063350883293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH3)) = N3.frac (1222857154503033357248251594175348458602016411200406490400900002063350883293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222857154503033357248251594175348458602016411200406490400900002063350883293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222857154503033357248251594175348458602016411200406490400900002063350883293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH3)) = q11EdgeS002G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 2 3 q11EdgeS002G038082F02AtanH3 q11EdgeS002G038082F02AtanH2 q11EdgeS002G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cede90040b18d891 : q11EdgeS002G038082F02AtanH1 = N3.frac (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanH1_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 1 5 = q11EdgeS002G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH1 = N3.frac (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cede90040b18d891
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH2 = N3.frac (1222857154503033357248251594175348458602016411200406490400900002063350883293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2db311e8e24955da
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2170246566005369542441 : Int) * (1222857154503033357248251594175348458602016411200406490400900002063350883293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2653901540275305763541853763638058796042389719027753582244784283194039660585376171976516601338213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH2) = N3.frac (-2653901540275305763541853763638058796042389719027753582244784283194039660585376171976516601338213) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2653901540275305763541853763638058796042389719027753582244784283194039660585376171976516601338213 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH2)) = N3.frac (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH2)) = q11EdgeS002G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 1 4 q11EdgeS002G038082F02AtanH2 q11EdgeS002G038082F02AtanH1 q11EdgeS002G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5bad4d96ca3818b9 : q11EdgeS002G038082F02AtanH0 = N3.frac (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanH0_exact : hsum (-q11EdgeS002G038082F02AtanDown ^ 2) 0 6 = q11EdgeS002G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge8 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (-2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G038082F02AtanH0 = N3.frac (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bad4d96ca3818b9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G038082F02AtanH1 = N3.frac (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cede90040b18d891
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2170246566005369542441 : Int) * (2464411124948375839402708216862194633570081333602906195706588272751469743616054459104544693810407067 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-5348379781144642352868577856748853040589878320525764573920949826773536960249494512974099349962686543808278252753742830547 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH1) = N3.frac (-5348379781144642352868577856748853040589878320525764573920949826773536960249494512974099349962686543808278252753742830547) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-5348379781144642352868577856748853040589878320525764573920949826773536960249494512974099349962686543808278252753742830547 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH1)) = N3.frac (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G038082F02AtanDown ^ 2)) * q11EdgeS002G038082F02AtanH1)) = q11EdgeS002G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G038082F02AtanDown ^ 2) 0 5 q11EdgeS002G038082F02AtanH1 q11EdgeS002G038082F02AtanH0 q11EdgeS002G038082F02AtanH1_exact hBridge33
theorem q11EdgeS002G038082F02AtanP0_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a02ab767803db97c : q11EdgeS002G038082F02AtanP1 = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP1_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP1 = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a02ab767803db97c
  have hBridge2 : q11EdgeS002G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP0 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2170246566005369542441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2170246566005369542441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP0 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 0 q11EdgeS002G038082F02AtanP0 q11EdgeS002G038082F02AtanP1 q11EdgeS002G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d3dc5d1e398c1fec : q11EdgeS002G038082F02AtanP2 = N3.frac (4709970157258098818087171847198025700238481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP2_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP2 = N3.frac (4709970157258098818087171847198025700238481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3dc5d1e398c1fec
  have hBridge2 : q11EdgeS002G038082F02AtanP1 = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a02ab767803db97c
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2170246566005369542441 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4709970157258098818087171847198025700238481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP1 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (4709970157258098818087171847198025700238481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4709970157258098818087171847198025700238481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4709970157258098818087171847198025700238481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP1 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 1 q11EdgeS002G038082F02AtanP1 q11EdgeS002G038082F02AtanP2 q11EdgeS002G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_46cca136d6709d4b : q11EdgeS002G038082F02AtanP3 = N3.frac (10221796559777159320297584195828083005593498937235085267550872121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP3_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP3 = N3.frac (10221796559777159320297584195828083005593498937235085267550872121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46cca136d6709d4b
  have hBridge2 : q11EdgeS002G038082F02AtanP2 = N3.frac (4709970157258098818087171847198025700238481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d3dc5d1e398c1fec
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4709970157258098818087171847198025700238481 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10221796559777159320297584195828083005593498937235085267550872121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP2 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (10221796559777159320297584195828083005593498937235085267550872121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10221796559777159320297584195828083005593498937235085267550872121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10221796559777159320297584195828083005593498937235085267550872121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP2 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 2 q11EdgeS002G038082F02AtanP2 q11EdgeS002G038082F02AtanP3 q11EdgeS002G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_684176abe382429a : q11EdgeS002G038082F02AtanP4 = N3.frac (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP4_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP4 = N3.frac (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_684176abe382429a
  have hBridge2 : q11EdgeS002G038082F02AtanP3 = N3.frac (10221796559777159320297584195828083005593498937235085267550872121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_46cca136d6709d4b
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10221796559777159320297584195828083005593498937235085267550872121 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP3 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP3 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 3 q11EdgeS002G038082F02AtanP3 q11EdgeS002G038082F02AtanP4 q11EdgeS002G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f2fb088a737c2a76 : q11EdgeS002G038082F02AtanP5 = N3.frac (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP5_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP5 = N3.frac (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2fb088a737c2a76
  have hBridge2 : q11EdgeS002G038082F02AtanP4 = N3.frac (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_684176abe382429a
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22183818882261880110561717449564525260341519607297298469556643636443754733980273187361 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP4 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP4 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 4 q11EdgeS002G038082F02AtanP4 q11EdgeS002G038082F02AtanP5 q11EdgeS002G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_453995672e29bfad : q11EdgeS002G038082F02AtanP6 = N3.frac (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanP6_exact : (q11EdgeS002G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS002G038082F02AtanP6 = N3.frac (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_453995672e29bfad
  have hBridge2 : q11EdgeS002G038082F02AtanP5 = N3.frac (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f2fb088a737c2a76
  have hBridge3 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46585905229 : Int) * (46585905229 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2170246566005369542441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G038082F02AtanDown ^ 2) = (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanDown) := pow_two q11EdgeS002G038082F02AtanDown
  have hBridge10 : (q11EdgeS002G038082F02AtanDown ^ 2) = N3.frac (2170246566005369542441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48144356750113920579642029973309804055871725910312050908318177891914739908026328711965586594062309234288201 : Int) * (2170246566005369542441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G038082F02AtanP5 * (q11EdgeS002G038082F02AtanDown ^ 2)) = N3.frac (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G038082F02AtanP5 * (q11EdgeS002G038082F02AtanDown ^ 2)) = q11EdgeS002G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G038082F02AtanDown ^ 2) 5 q11EdgeS002G038082F02AtanP5 q11EdgeS002G038082F02AtanP6 q11EdgeS002G038082F02AtanP5_exact hBridge19
def q11EdgeS002G038082F02AtanSeries : QI := ⟨((6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Rat) / (45045 * 2 ^ 520)), ((6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082F02AtanShifted : QI := ⟨((6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Rat) / (45045 * 2 ^ 520)), ((6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G038082F02AtanPositive : QI := ⟨((4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G038082F02AtanValue : QI := ⟨((1680550767747 : Rat) / 1099511627776), ((1680550767749 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f959e1dc32f5628f : q11EdgeS002G038082F02AtanSeries.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_69aa86fd932612ac : q11EdgeS002G038082F02AtanSeries.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanSeries_exact : atser q11EdgeS002G038082F02AtanRatio = q11EdgeS002G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G038082F02AtanRatio q11EdgeS002G038082F02AtanDown q11EdgeS002G038082F02AtanUp q11EdgeS002G038082F02AtanH0 q11EdgeS002G038082F02AtanP6 q11EdgeS002G038082F02AtanSeries
    q11EdgeS002G038082F02AtanDown_exact q11EdgeS002G038082F02AtanUp_exact q11EdgeS002G038082F02AtanH0_exact q11EdgeS002G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02AtanDown = N3.frac (46585905229) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G038082F02AtanUp = N3.frac (23292952615) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G038082F02AtanH0 = N3.frac (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5bad4d96ca3818b9
  have hBridge7 : q11EdgeS002G038082F02AtanP6 = N3.frac (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_453995672e29bfad
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46585905229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46585905229 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (46585905229 : Int) * (8942147447789993620804891353133687291511840693832733707384313720586570473328105244878747049765714899381596212632816321717293 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (416578033546488868313331231276727528329692306694237337270199456468450358360592783160059147656648940956024311868457713738886186228425097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) = N3.frac (416578033546488868313331231276727528329692306694237337270199456468450358360592783160059147656648940956024311868457713738886186228425097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46585905229 : Int) * (104485124909472169413629226586981965106917566383467349639722046322211050506299719831420141224503678687492335882599742707695038641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) = N3.frac (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat)) = N3.frac (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((416578033546488868313331231276727528329692306694237337270199456468450358360592783160059147656648940956024311868457713738886186228425097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) - ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat))) = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((416578033546488868313331231276727528329692306694237337270199456468450358360592783160059147656648940956024311868457713738886186228425097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4867534126872897688716363650725708951603046599855526222731898543868471996623011215535790555566524387897385067090627683920464919163118953789 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6546955228302314071439210136619498970332535732912263614705346071157463008782477753171800316984882162891635956724983911627366024505475050031007897668521765766821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) + ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat))) = N3.frac (6546955228302314071439210136619498970332535732912263614705346071157463008782477753171800316984882162891635956724983911627366024505475050031007897668521765766821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23292952615 : Int) * 1099511627776 - (46585905229 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G038082F02AtanUp - q11EdgeS002G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6546955228302314071439210136619498970332535732912263614705346071157463008782477753171800316984882162891635956724983911627366024505475050031007897668521765766821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) + ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F02AtanUp - q11EdgeS002G038082F02AtanDown)) = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G038082F02AtanSeries.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f959e1dc32f5628f
  have hBridge52 : q11EdgeS002G038082F02AtanSeries.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69aa86fd932612ac
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) - ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat))) = q11EdgeS002G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanH0) + ((q11EdgeS002G038082F02AtanDown * q11EdgeS002G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS002G038082F02AtanUp - q11EdgeS002G038082F02AtanDown)) = q11EdgeS002G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2201948994cda24d : q11EdgeS002G038082F02AtanShifted.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bf86146f6479e134 : q11EdgeS002G038082F02AtanShifted.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanShifted_exact : atanS q11EdgeS002G038082F02AtanReduced = q11EdgeS002G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G038082F02AtanReduced q11EdgeS002G038082F02AtanRatio q11EdgeS002G038082F02AtanIndex q11EdgeS002G038082F02AtanSeries q11EdgeS002G038082F02AtanShifted
    q11EdgeS002G038082F02AtanIndex_exact q11EdgeS002G038082F02AtanRatio_exact q11EdgeS002G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02AtanSeries.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f959e1dc32f5628f
  have hBridge5 : q11EdgeS002G038082F02AtanSeries.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_69aa86fd932612ac
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G038082F02AtanSeries.lo) = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G038082F02AtanSeries.hi) = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G038082F02AtanShifted.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2201948994cda24d
  have hBridge17 : q11EdgeS002G038082F02AtanShifted.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf86146f6479e134
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G038082F02AtanSeries.lo) = q11EdgeS002G038082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G038082F02AtanSeries.hi) = q11EdgeS002G038082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G038082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d23870fc84a4d607 : q11EdgeS002G038082F02AtanPositive.lo = N3.frac (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a6be833c3c35b31 : q11EdgeS002G038082F02AtanPositive.hi = N3.frac (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G038082F02AtanPositive_exact : atanP q11EdgeS002G038082F02AtanMagnitude = q11EdgeS002G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G038082F02AtanMagnitude q11EdgeS002G038082F02AtanReduced q11EdgeS002G038082F02AtanShifted q11EdgeS002G038082F02AtanPositive
    q11EdgeS002G038082F02AtanReduced_exact q11EdgeS002G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02AtanMagnitude = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (1 : Int) * 260886698525000000000 < (6157397975763116798309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5896511277238116798308 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G038082F02AtanShifted.lo = N3.frac (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2201948994cda24d
  have hBridge24 : q11EdgeS002G038082F02AtanShifted.hi = N3.frac (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf86146f6479e134
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6546955228442933234888194006682083017548568909154709218041689696647913734028802623146936659343201351304130952565878315739729785833800504095481438480143606744741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F02AtanShifted.hi) = N3.frac (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6546955228302314037707198637390317987528135633383100580096233134158666285250420844163289380387414439228607406648969903498487509567425200462186007868107416009051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F02AtanShifted.lo) = N3.frac (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G038082F02AtanPositive.lo = N3.frac (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23870fc84a4d607
  have hBridge46 : q11EdgeS002G038082F02AtanPositive.hi = N3.frac (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a6be833c3c35b31
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G038082F02AtanShifted.hi) = q11EdgeS002G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G038082F02AtanShifted.lo) = q11EdgeS002G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G038082F02AtanValue_exact : atanI q11EdgeS002G038082F02AtanArgument = q11EdgeS002G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G038082F02AtanArgument q11EdgeS002G038082F02AtanMagnitude q11EdgeS002G038082F02AtanPositive q11EdgeS002G038082F02AtanValue
    q11EdgeS002G038082F02AtanMagnitude_exact q11EdgeS002G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02AtanArgument = N3.frac (6157397975763116798309) (260886698525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (260886698525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260886698524999999999 rfl
  have hInt7 : (0 : Int) * 260886698525000000000 ≤ (6157397975763116798309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157397975763116798309 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G038082F02AtanPositive.lo = N3.frac (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d23870fc84a4d607
  have hBridge10 : q11EdgeS002G038082F02AtanPositive.hi = N3.frac (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a6be833c3c35b31
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1680550767747 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1012583688574117347846944543083199842656704681671067871184837982072773047705258346885059554000612931044672111803418731491607483292343943148843665950138578880112748749737951232 rfl
  have hInt13 : (4507401334651546612807181577923656416057277689244463520156778387319235769589137546114163956505019558781066998336970705938401705025963590863046856109282261466164539946185061807 : Int) * 1099511627776 < ((1680550767747 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1936413910079516862847938054788784233575268137609129197660659211445033889475712959609278472175794124132561701927100136480596343129844207452900004555130259519887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G038082F02AtanPositive.lo) = N3.frac (1680550767747) 1099511627776 := root129_rdn_cert (1680550767747 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1680550767749 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1012584412197956894177560592681389184231742071859612547226630224601657937579443529665359559635984445978782496383812078644174562187876889093608468541518374585878453218101428223 rfl
  have hInt17 : (4507401334654228711156830194634190002874996816508642025703829070249736475864959533176259203024034975007361998288350414482439010040248648727407681275710909104238146299199687249 : Int) * 1099511627776 ≤ (1680550767749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1936413186455677316517322005190594892000230747420584521618866968916148999601527776828978466540422609198451317346706789328029264234311261508135201963750463814121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G038082F02AtanPositive.hi) = N3.frac (1680550767749) 1099511627776 := root129_rup_cert (1680550767749 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G038082F02AtanValue.lo = N3.frac (1680550767747) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G038082F02AtanValue.hi = N3.frac (1680550767749) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680550767747 : Int) * 1099511627776 = (1680550767747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G038082F02AtanPositive.lo) = q11EdgeS002G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680550767749 : Int) * 1099511627776 = (1680550767749 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G038082F02AtanPositive.hi) = q11EdgeS002G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G038082F02 : EV := ⟨⟨((1750823715817 : Rat) / 549755813888), ((3501647431777 : Rat) / 1099511627776)⟩, ⟨((1745073855927 : Rat) / 1099511627776), ((436268463989 : Rat) / 274877906944)⟩, ⟨((1680550767747 : Rat) / 1099511627776), ((1680550767749 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G038082F02AtU_exact : edge q11EdgeS002G038082F02U q11EdgeS002G038082Y = q11EdgeS002G038082F02 := by
  refine q11Edge082_exact q11EdgeS002G038082F02U q11EdgeS002G038082Y q11EdgeS002G038082F02LogArgument q11EdgeS002G038082F02AtanArgument q11EdgeS002G038082F02LogValue q11EdgeS002G038082F02AtanValue q11EdgeS002G038082F02
    q11EdgeS002G038082F02LogArgument_exact q11EdgeS002G038082F02AtanArgument_exact q11EdgeS002G038082F02LogValue_exact q11EdgeS002G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G038082F02U = N3.frac (6157397975763116798309) (1260383001005667205000) := rfl
  have hBridge5 : q11EdgeS002G038082Y = N3.frac (52177339705000000) (252076600201133441) := rfl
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
  have hInt17 : 0 < (1260383001005667205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1260383001005667204999 rfl
  have hInt18 : (0 : Int) * 1260383001005667205000 ≤ (6157397975763116798309 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6157397975763116798309 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252076600201133441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252076600201133440 rfl
  have hInt22 : (0 : Int) * 252076600201133441 ≤ (52177339705000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52177339705000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G038082F02LogValue.lo = N3.frac (1745073855927) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G038082F02LogValue.hi = N3.frac (436268463989) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1745073855927 : Int) * (1099511627776 : Int) = (1745073855927 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) = N3.frac (1745073855927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (436268463989 : Int) * (274877906944 : Int) = (436268463989 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) = N3.frac (436268463989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G038082F02AtanValue.lo = N3.frac (1680550767747) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G038082F02AtanValue.hi = N3.frac (1680550767749) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1745073855927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (645562228151 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (645562228151) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6157397975763116798309 : Int) * (645562228151 : Int) * (1385805765056940993570490286080000 : Int) = (3974983556846094774880815308996659 : Int) * 1260383001005667205000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (3974983556846094774880815308996659) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (52177339705000000 : Int) * (1680550767747 : Int) * (4330643015802940604907782144 : Int) = (1370104192191152757728671875 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.lo) = N3.frac (1370104192191152757728671875) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1385805765056940993570490286080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3974983556846094774880815308996659 : Int) * 4330643015802940604907782144 + (1370104192191152757728671875 : Int) * 1385805765056940993570490286080000) * (1385805765056940993570490286080000 : Int) = (4413416898347263657353990308996659 : Int) * 1385805765056940993570490286080000 * 4330643015802940604907782144 := rfl
  have hBridge57 : ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.lo)) = N3.frac (4413416898347263657353990308996659) (1385805765056940993570490286080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((436268463989 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (161390557045 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (161390557045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1260383001005667205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (69290288252847049678524514304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6157397975763116798309 : Int) * (161390557045 : Int) * (69290288252847049678524514304000 : Int) = (198749177851232965808897284807381 : Int) * 1260383001005667205000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (198749177851232965808897284807381) (69290288252847049678524514304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252076600201133441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (52177339705000000 : Int) * (1680550767749 : Int) * (4330643015802940604907782144 : Int) = (1370104192192783299594453125 : Int) * 252076600201133441 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.hi) = N3.frac (1370104192192783299594453125) (4330643015802940604907782144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (69290288252847049678524514304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4330643015802940604907782144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (69290288252847049678524514304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((198749177851232965808897284807381 : Int) * 4330643015802940604907782144 + (1370104192192783299594453125 : Int) * 69290288252847049678524514304000) * (69290288252847049678524514304000 : Int) = (220670844926317498602408534807381 : Int) * 69290288252847049678524514304000 * 4330643015802940604907782144 := rfl
  have hBridge77 : ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.hi)) = N3.frac (220670844926317498602408534807381) (69290288252847049678524514304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1385805765056940993570490286080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3501647431634 : Int) * 1385805765056940993570490286080000 ≤ (4413416898347263657353990308996659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677134111937580107667852580880384 rfl
  have hInt80 : (4413416898347263657353990308996659 : Int) * 1099511627776 < ((3501647431634 : Int)+1) * 1385805765056940993570490286080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708671653119360885902637705199615 rfl
  have hBridge81 : (rdn ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.lo))) = N3.frac (3501647431634) 1099511627776 := root129_rdn_cert (3501647431634 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (69290288252847049678524514304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3501647431777 : Int)-1) * 69290288252847049678524514304000 < (220670844926317498602408534807381 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40010042782761206559261805510655 rfl
  have hInt84 : (220670844926317498602408534807381 : Int) * 1099511627776 ≤ (3501647431777 : Int) * 69290288252847049678524514304000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29280245470085843119262708793344 rfl
  have hBridge85 : (rup ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.hi))) = N3.frac (3501647431777) 1099511627776 := root129_rup_cert (3501647431777 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G038082F02.g.lo = N3.frac (1750823715817) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3501647431634 : Int) * 549755813888 = (1750823715817 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.lo))) = q11EdgeS002G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G038082F02.g.hi = N3.frac (3501647431777) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3501647431777 : Int) * 1099511627776 = (3501647431777 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G038082Y * q11EdgeS002G038082F02AtanValue.hi))) = q11EdgeS002G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G038082F02.l.lo = N3.frac (1745073855927) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1745073855927 : Int) * 1099511627776 = (1745073855927 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.lo) = q11EdgeS002G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G038082F02.l.hi = N3.frac (436268463989) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (436268463989 : Int) * 274877906944 = (436268463989 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G038082F02LogValue.hi) = q11EdgeS002G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G038082F02.a.lo = N3.frac (1680550767747) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680550767747 : Int) * 1099511627776 = (1680550767747 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G038082F02AtanValue.lo = q11EdgeS002G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G038082F02.a.hi = N3.frac (1680550767749) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680550767749 : Int) * 1099511627776 = (1680550767749 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G038082F02AtanValue.hi = q11EdgeS002G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G038082F02_exact : edge (q11EdgeS002G038082X + frequencyEdge 2) q11EdgeS002G038082Y = q11EdgeS002G038082F02 := by
  rw [q11EdgeS002G038082F02U_exact]
  exact q11EdgeS002G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
