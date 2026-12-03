/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G038.Coordinates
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
def q11EdgeS003G038082F02U : Rat := ((25212853139553263122781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082F02LogArgument : Rat := ((643285337573056841688432356602147383881173961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082F02AtanArgument : Rat := ((25212853139553263122781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082F02U_exact : q11EdgeS003G038082X + frequencyEdge 2 = q11EdgeS003G038082F02U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 2 + (5 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (25212853139553263122781 : Int) * 5289749399758814845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G038082X + frequencyEdge 2) = N3.frac (25212853139553263122781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082F02U = N3.frac (25212853139553263122781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (25212853139553263122781 : Int) * 5289749399758814845000 = (25212853139553263122781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X + frequencyEdge 2) = q11EdgeS003G038082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082F02LogArgument_exact : q11EdgeS003G038082F02U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082F02LogArgument := by
  have hBridge1 : q11EdgeS003G038082F02U = N3.frac (25212853139553263122781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25212853139553263122781 : Int) * (25212853139553263122781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (635687963436680837045109856602147383881173961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082F02U * q11EdgeS003G038082F02U) = N3.frac (635687963436680837045109856602147383881173961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02U ^ 2) = (q11EdgeS003G038082F02U * q11EdgeS003G038082F02U) := pow_two q11EdgeS003G038082F02U
  have hBridge8 : (q11EdgeS003G038082F02U ^ 2) = N3.frac (635687963436680837045109856602147383881173961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((635687963436680837045109856602147383881173961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082F02U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082F02LogArgument = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 = (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082F02U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082F02AtanArgument_exact : q11EdgeS003G038082F02U / q11EdgeS003G038082Y = q11EdgeS003G038082F02AtanArgument := by
  have hBridge1 : q11EdgeS003G038082F02U = N3.frac (25212853139553263122781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (25212853139553263122781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (25212853139553263122781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082F02U / q11EdgeS003G038082Y) = N3.frac (25212853139553263122781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082F02AtanArgument = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25212853139553263122781 : Int) * 2756333458850000000000 = (25212853139553263122781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082F02U / q11EdgeS003G038082Y) = q11EdgeS003G038082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082F02LogK : Int := 5
def q11EdgeS003G038082F02LogDown : Rat := ((789920354813 : Rat) / 1099511627776)
def q11EdgeS003G038082F02LogUp : Rat := ((394960177407 : Rat) / 549755813888)
def q11EdgeS003G038082F02LogY : Rat := ((-309591272963 : Rat) / 1889431982589)
theorem q11EdgeS003G038082F02LogK_exact : logRed q11EdgeS003G038082F02LogArgument = q11EdgeS003G038082F02LogK := by
  have hBridge1 : q11EdgeS003G038082F02LogArgument = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9488244982508822783789253846633451892268359 : Int) * 643285337573056841688432356602147383881173961 + (218131982347190212195257192995650988273547767 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082F02LogArgument.num = (643285337573056841688432356602147383881173961 : Int) ∧ q11EdgeS003G038082F02LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (-9488244982508822783789253846633451892268359) (218131982347190212195257192995650988273547767) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 643285337573056841688432356602147383881173961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643285337573056841688432356602147383881173961 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643285337573056841688432356602147383881173961 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (447703179395979871074525700463877984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643285337573056841688432356602147383881173961 : Int) * 1 * (447703179395979871074525700463877984400000000 : Int) = (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082F02LogArgument / pow2z (4 : Int)) = N3.frac (643285337573056841688432356602147383881173961) (447703179395979871074525700463877984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (447703179395979871074525700463877984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447703179395979871074525700463877984399999999 rfl
  have hInt41 : (4 : Int) * 447703179395979871074525700463877984400000000 < (643285337573056841688432356602147383881173961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139043295135251040767194267950930214043521882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G038082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643285337573056841688432356602147383881173961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G038082F02LogArgument (4) he hBridge42
theorem q11EdgeS003G038082F02LogDown_exact : rdn (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK) = q11EdgeS003G038082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogArgument = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895406358791959742149051400927755968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643285337573056841688432356602147383881173961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK) = N3.frac (643285337573056841688432356602147383881173961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (895406358791959742149051400927755968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (789920354813 : Int) * 895406358791959742149051400927755968800000000 ≤ (643285337573056841688432356602147383881173961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 624159755031122885067058213874968586535540736 rfl
  have hInt18 : (643285337573056841688432356602147383881173961 : Int) * 1099511627776 < ((789920354813 : Int)+1) * 895406358791959742149051400927755968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 271246603760836857081993187052787382264459263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK)) = N3.frac (789920354813) 1099511627776 := root129_rdn_cert (789920354813 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F02LogDown = N3.frac (789920354813) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789920354813 : Int) * 1099511627776 = (789920354813 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK)) = q11EdgeS003G038082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F02LogUp_exact : rup (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK) = q11EdgeS003G038082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G038082F02LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogArgument = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895406358791959742149051400927755968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643285337573056841688432356602147383881173961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (643285337573056841688432356602147383881173961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK) = N3.frac (643285337573056841688432356602147383881173961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (895406358791959742149051400927755968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((789920354814 : Int)-1) * 895406358791959742149051400927755968800000000 < (643285337573056841688432356602147383881173961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 624159755031122885067058213874968586535540735 rfl
  have hInt18 : (643285337573056841688432356602147383881173961 : Int) * 1099511627776 ≤ (789920354814 : Int) * 895406358791959742149051400927755968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271246603760836857081993187052787382264459264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK)) = N3.frac (789920354814) 1099511627776 := root129_rup_cert (789920354814 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F02LogUp = N3.frac (394960177407) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (789920354814 : Int) * 549755813888 = (394960177407 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082F02LogArgument / pow2z q11EdgeS003G038082F02LogK)) = q11EdgeS003G038082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F02LogY_exact : logCoordinate q11EdgeS003G038082F02LogDown = q11EdgeS003G038082F02LogY := by
  have hBridge1 : q11EdgeS003G038082F02LogDown = N3.frac (789920354813) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((789920354813 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-309591272963 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082F02LogDown - (1 : Rat)) = N3.frac (-309591272963) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((789920354813 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1889431982589 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082F02LogDown + (1 : Rat)) = N3.frac (1889431982589) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-309591272963 : Int) * 1099511627776 * (1889431982589 : Int) = (-309591272963 : Int) * 1099511627776 * (1889431982589 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082F02LogDown - (1 : Rat)) / (q11EdgeS003G038082F02LogDown + (1 : Rat))) = N3.frac (-309591272963) (1889431982589) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082F02LogDown = ((q11EdgeS003G038082F02LogDown - (1 : Rat)) / (q11EdgeS003G038082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082F02LogDown = N3.frac (-309591272963) (1889431982589) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt23 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-309591272963 : Int) * 1889431982589 = (-309591272963 : Int) * 1889431982589 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082F02LogDown = q11EdgeS003G038082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082F02LogH0 : Rat := ((10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692 : Rat) / 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685)
def q11EdgeS003G038082F02LogH1 : Rat := ((1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103 : Rat) / 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485)
def q11EdgeS003G038082F02LogH2 : Rat := ((170091688958153973064111396427173952099675696320450102991180295465781131232 : Rat) / 834120911854598808481868899268042806570223140603622132171359553049249759285)
def q11EdgeS003G038082F02LogH3 : Rat := ((47727324313985726984366680778970639117163969170125 : Rat) / 327110526572478039634602878632585764611831933247519)
def q11EdgeS003G038082F02LogH4 : Rat := ((1486374303399475857917276 : Rat) / 13089828461710730396857377)
def q11EdgeS003G038082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F02LogP1 : Rat := ((95846756294850774799369 : Rat) / 3569953216830199199142921)
def q11EdgeS003G038082F02LogP2 : Rat := ((9186600692244516624149118393716213362202798161 : Rat) / 12744565970356287258491021245425419400460984412241)
def q11EdgeS003G038082F02LogP3 : Rat := ((880505877727667609093479590942671494505310085315788857867315177160409 : Rat) / 45497504282978116826283758141893243994739444032924843572983248348140895961)
def q11EdgeS003G038082F02LogP4 : Rat := ((84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921 : Rat) / 162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081)
def q11EdgeS003G038082F02LogP5 : Rat := ((8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849 : Rat) / 579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601)
def q11EdgeS003G038082F02LogP6 : Rat := ((775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281 : Rat) / 2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521)
theorem q11EdgeS003G038082F02LogH6_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 6 0 = q11EdgeS003G038082F02LogH6 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082F02LogH5_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 5 1 = q11EdgeS003G038082F02LogH5 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3569953216830199199142921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH6)) = q11EdgeS003G038082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 5 0 q11EdgeS003G038082F02LogH6 q11EdgeS003G038082F02LogH5 q11EdgeS003G038082F02LogH6_exact hBridge32
theorem q11EdgeS003G038082F02LogH4_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 4 2 = q11EdgeS003G038082F02LogH4 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH4 = N3.frac (1486374303399475857917276) (13089828461710730396857377) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39269485385132191190572131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (1 : Int) * (39269485385132191190572131 : Int) = (95846756294850774799369 : Int) * 3569953216830199199142921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH5) = N3.frac (95846756294850774799369) (39269485385132191190572131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39269485385132191190572131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13089828461710730396857377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39269485385132191190572131 + (95846756294850774799369 : Int) * 9) * (13089828461710730396857377 : Int) = (1486374303399475857917276 : Int) * 9 * 39269485385132191190572131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH5)) = N3.frac (1486374303399475857917276) (13089828461710730396857377) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13089828461710730396857377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13089828461710730396857377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1486374303399475857917276 : Int) * 13089828461710730396857377 = (1486374303399475857917276 : Int) * 13089828461710730396857377 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH5)) = q11EdgeS003G038082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 4 1 q11EdgeS003G038082F02LogH5 q11EdgeS003G038082F02LogH4 q11EdgeS003G038082F02LogH5_exact hBridge32
theorem q11EdgeS003G038082F02LogH3_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 3 3 = q11EdgeS003G038082F02LogH3 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH3 = N3.frac (47727324313985726984366680778970639117163969170125) (327110526572478039634602878632585764611831933247519) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH4 = N3.frac (1486374303399475857917276) (13089828461710730396857377) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13089828461710730396857377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46730075224639719947800411233226537801690276178217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (1486374303399475857917276 : Int) * (46730075224639719947800411233226537801690276178217 : Int) = (142464155620858148080895649392014473639098998844 : Int) * 3569953216830199199142921 * 13089828461710730396857377 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH4) = N3.frac (142464155620858148080895649392014473639098998844) (46730075224639719947800411233226537801690276178217) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46730075224639719947800411233226537801690276178217 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (327110526572478039634602878632585764611831933247519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46730075224639719947800411233226537801690276178217 + (142464155620858148080895649392014473639098998844 : Int) * 7) * (327110526572478039634602878632585764611831933247519 : Int) = (47727324313985726984366680778970639117163969170125 : Int) * 7 * 46730075224639719947800411233226537801690276178217 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH4)) = N3.frac (47727324313985726984366680778970639117163969170125) (327110526572478039634602878632585764611831933247519) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (327110526572478039634602878632585764611831933247519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (327110526572478039634602878632585764611831933247519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47727324313985726984366680778970639117163969170125 : Int) * 327110526572478039634602878632585764611831933247519 = (47727324313985726984366680778970639117163969170125 : Int) * 327110526572478039634602878632585764611831933247519 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH4)) = q11EdgeS003G038082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 3 2 q11EdgeS003G038082F02LogH4 q11EdgeS003G038082F02LogH3 q11EdgeS003G038082F02LogH4_exact hBridge32
theorem q11EdgeS003G038082F02LogH2_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 2 4 = q11EdgeS003G038082F02LogH2 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH2 = N3.frac (170091688958153973064111396427173952099675696320450102991180295465781131232) (834120911854598808481868899268042806570223140603622132171359553049249759285) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH3 = N3.frac (47727324313985726984366680778970639117163969170125) (327110526572478039634602878632585764611831933247519) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (327110526572478039634602878632585764611831933247519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166824182370919761696373779853608561314044628120724426434271910609849951857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (47727324313985726984366680778970639117163969170125 : Int) * (166824182370919761696373779853608561314044628120724426434271910609849951857 : Int) = (653501317446842273547523314713078157126213639945135311381676971186235875 : Int) * 3569953216830199199142921 * 327110526572478039634602878632585764611831933247519 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH3) = N3.frac (653501317446842273547523314713078157126213639945135311381676971186235875) (166824182370919761696373779853608561314044628120724426434271910609849951857) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166824182370919761696373779853608561314044628120724426434271910609849951857 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834120911854598808481868899268042806570223140603622132171359553049249759285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 166824182370919761696373779853608561314044628120724426434271910609849951857 + (653501317446842273547523314713078157126213639945135311381676971186235875 : Int) * 5) * (834120911854598808481868899268042806570223140603622132171359553049249759285 : Int) = (170091688958153973064111396427173952099675696320450102991180295465781131232 : Int) * 5 * 166824182370919761696373779853608561314044628120724426434271910609849951857 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH3)) = N3.frac (170091688958153973064111396427173952099675696320450102991180295465781131232) (834120911854598808481868899268042806570223140603622132171359553049249759285) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834120911854598808481868899268042806570223140603622132171359553049249759285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834120911854598808481868899268042806570223140603622132171359553049249759285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (170091688958153973064111396427173952099675696320450102991180295465781131232 : Int) * 834120911854598808481868899268042806570223140603622132171359553049249759285 = (170091688958153973064111396427173952099675696320450102991180295465781131232 : Int) * 834120911854598808481868899268042806570223140603622132171359553049249759285 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH3)) = q11EdgeS003G038082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 2 3 q11EdgeS003G038082F02LogH3 q11EdgeS003G038082F02LogH2 q11EdgeS003G038082F02LogH3_exact hBridge32
theorem q11EdgeS003G038082F02LogH1_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 1 5 = q11EdgeS003G038082F02LogH1 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH1 = N3.frac (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103) (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH2 = N3.frac (170091688958153973064111396427173952099675696320450102991180295465781131232) (834120911854598808481868899268042806570223140603622132171359553049249759285) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834120911854598808481868899268042806570223140603622132171359553049249759285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (170091688958153973064111396427173952099675696320450102991180295465781131232 : Int) * (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) = (16302736659351744342951433250093593709512041404178197956609854518827734104188542056536770659792608 : Int) * 3569953216830199199142921 * 834120911854598808481868899268042806570223140603622132171359553049249759285 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH2) = N3.frac (16302736659351744342951433250093593709512041404178197956609854518827734104188542056536770659792608) (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 + (16302736659351744342951433250093593709512041404178197956609854518827734104188542056536770659792608 : Int) * 3) * (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) = (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103 : Int) * 3 * 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH2)) = N3.frac (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103) (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103 : Int) * 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 = (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103 : Int) * 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH2)) = q11EdgeS003G038082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 1 4 q11EdgeS003G038082F02LogH2 q11EdgeS003G038082F02LogH1 q11EdgeS003G038082F02LogH2_exact hBridge32
theorem q11EdgeS003G038082F02LogH0_exact : hsum (q11EdgeS003G038082F02LogY ^ 2) 0 6 = q11EdgeS003G038082F02LogH0 := by
  have hBridge1 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt2 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge6 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge8 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F02LogH0 = N3.frac (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692) (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F02LogH1 = N3.frac (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103) (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485) := rfl
  have hInt19 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (95846756294850774799369 : Int) * (1008893614159573095589507061497927775657316054704218246800655331720840032431275091040103983180383103 : Int) * (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) = (96699180363783811382217925684934807228467785801312884063428360686498898695381997774701370975169345990619688466991382662007 : Int) * 3569953216830199199142921 * 2977772632500664053739666884743502545843412039900120146532136431606036894981259646950701637561771485 := rfl
  have hBridge23 : ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH1) = N3.frac (96699180363783811382217925684934807228467785801312884063428360686498898695381997774701370975169345990619688466991382662007) (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 + (96699180363783811382217925684934807228467785801312884063428360686498898695381997774701370975169345990619688466991382662007 : Int) * 1) * (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) = (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692 : Int) * 1 * 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH1)) = N3.frac (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692) (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692 : Int) * 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 = (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692 : Int) * 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F02LogY ^ 2) * q11EdgeS003G038082F02LogH1)) = q11EdgeS003G038082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 0 5 q11EdgeS003G038082F02LogH1 q11EdgeS003G038082F02LogH0 q11EdgeS003G038082F02LogH1_exact hBridge32
theorem q11EdgeS003G038082F02LogP0_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F02LogP0 := by
  have hBridge1 : q11EdgeS003G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082F02LogP1_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F02LogP1 := by
  have hBridge1 : q11EdgeS003G038082F02LogP1 = N3.frac (95846756294850774799369) (3569953216830199199142921) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (95846756294850774799369 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP0 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95846756294850774799369 : Int) * 3569953216830199199142921 = (95846756294850774799369 : Int) * 3569953216830199199142921 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP0 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 0 q11EdgeS003G038082F02LogP0 q11EdgeS003G038082F02LogP1 q11EdgeS003G038082F02LogP0_exact hBridge19
theorem q11EdgeS003G038082F02LogP2_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F02LogP2 := by
  have hBridge1 : q11EdgeS003G038082F02LogP2 = N3.frac (9186600692244516624149118393716213362202798161) (12744565970356287258491021245425419400460984412241) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP1 = N3.frac (95846756294850774799369) (3569953216830199199142921) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12744565970356287258491021245425419400460984412241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (95846756294850774799369 : Int) * (95846756294850774799369 : Int) * (12744565970356287258491021245425419400460984412241 : Int) = (9186600692244516624149118393716213362202798161 : Int) * 3569953216830199199142921 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP1 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (9186600692244516624149118393716213362202798161) (12744565970356287258491021245425419400460984412241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12744565970356287258491021245425419400460984412241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12744565970356287258491021245425419400460984412241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9186600692244516624149118393716213362202798161 : Int) * 12744565970356287258491021245425419400460984412241 = (9186600692244516624149118393716213362202798161 : Int) * 12744565970356287258491021245425419400460984412241 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP1 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 1 q11EdgeS003G038082F02LogP1 q11EdgeS003G038082F02LogP2 q11EdgeS003G038082F02LogP1_exact hBridge19
theorem q11EdgeS003G038082F02LogP3_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F02LogP3 := by
  have hBridge1 : q11EdgeS003G038082F02LogP3 = N3.frac (880505877727667609093479590942671494505310085315788857867315177160409) (45497504282978116826283758141893243994739444032924843572983248348140895961) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP2 = N3.frac (9186600692244516624149118393716213362202798161) (12744565970356287258491021245425419400460984412241) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (12744565970356287258491021245425419400460984412241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45497504282978116826283758141893243994739444032924843572983248348140895961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9186600692244516624149118393716213362202798161 : Int) * (95846756294850774799369 : Int) * (45497504282978116826283758141893243994739444032924843572983248348140895961 : Int) = (880505877727667609093479590942671494505310085315788857867315177160409 : Int) * 12744565970356287258491021245425419400460984412241 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP2 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (880505877727667609093479590942671494505310085315788857867315177160409) (45497504282978116826283758141893243994739444032924843572983248348140895961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45497504282978116826283758141893243994739444032924843572983248348140895961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45497504282978116826283758141893243994739444032924843572983248348140895961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (880505877727667609093479590942671494505310085315788857867315177160409 : Int) * 45497504282978116826283758141893243994739444032924843572983248348140895961 = (880505877727667609093479590942671494505310085315788857867315177160409 : Int) * 45497504282978116826283758141893243994739444032924843572983248348140895961 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP2 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 2 q11EdgeS003G038082F02LogP2 q11EdgeS003G038082F02LogP3 q11EdgeS003G038082F02LogP2_exact hBridge19
theorem q11EdgeS003G038082F02LogP4_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F02LogP4 := by
  have hBridge1 : q11EdgeS003G038082F02LogP4 = N3.frac (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921) (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP3 = N3.frac (880505877727667609093479590942671494505310085315788857867315177160409) (45497504282978116826283758141893243994739444032924843572983248348140895961) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (45497504282978116826283758141893243994739444032924843572983248348140895961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (880505877727667609093479590942671494505310085315788857867315177160409 : Int) * (95846756294850774799369 : Int) * (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 : Int) = (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921 : Int) * 45497504282978116826283758141893243994739444032924843572983248348140895961 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP3 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921) (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921 : Int) * 162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 = (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921 : Int) * 162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP3 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 3 q11EdgeS003G038082F02LogP3 q11EdgeS003G038082F02LogP4 q11EdgeS003G038082F02LogP3_exact hBridge19
theorem q11EdgeS003G038082F02LogP5_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F02LogP5 := by
  have hBridge1 : q11EdgeS003G038082F02LogP5 = N3.frac (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849) (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP4 = N3.frac (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921) (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84393632278747432041287378273291869478101563366481393264108834911941187095435581658104981921 : Int) * (95846756294850774799369 : Int) * (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 : Int) = (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849 : Int) * 162423961772763493840345466440554684318731565812733826174480168996692921544432344379129180230642081 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP4 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849) (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849 : Int) * 579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 = (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849 : Int) * 579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP4 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 4 q11EdgeS003G038082F02LogP4 q11EdgeS003G038082F02LogP5 q11EdgeS003G038082F02LogP4_exact hBridge19
theorem q11EdgeS003G038082F02LogP6_exact : (q11EdgeS003G038082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F02LogP6 := by
  have hBridge1 : q11EdgeS003G038082F02LogP6 = N3.frac (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281) (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521) := rfl
  have hBridge2 : q11EdgeS003G038082F02LogP5 = N3.frac (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849) (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601) := rfl
  have hBridge3 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hInt4 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge8 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge10 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge9.trans hBridge8
  have hInt11 : (579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8088855905858356970009570800155946574374189413673951100782736124470849692048059021193971530890201043120578147207849 : Int) * (95846756294850774799369 : Int) * (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 : Int) = (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281 : Int) * 579845944820982339028106156113699639532906416860144099174835297045747790345103912059025664497121331646897708469636715858601 * 3569953216830199199142921 := rfl
  have hBridge15 : (q11EdgeS003G038082F02LogP5 * (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281) (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281 : Int) * 2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 = (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281 : Int) * 2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 := rfl
  have hBridge19 : (q11EdgeS003G038082F02LogP5 * (q11EdgeS003G038082F02LogY ^ 2)) = q11EdgeS003G038082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02LogY ^ 2) 5 q11EdgeS003G038082F02LogP5 q11EdgeS003G038082F02LogP6 q11EdgeS003G038082F02LogP5_exact hBridge19
def q11EdgeS003G038082F02LogPositive : QI := ⟨((3447020235309 : Rat) / 1099511627776), ((3447020235589 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082F02LogPositive_exact : logPos q11EdgeS003G038082F02LogArgument q11EdgeS003G038082F02LogK = q11EdgeS003G038082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082F02LogArgument q11EdgeS003G038082F02LogK q11EdgeS003G038082F02LogDown q11EdgeS003G038082F02LogUp q11EdgeS003G038082F02LogY q11EdgeS003G038082F02LogH0 q11EdgeS003G038082F02LogP6 q11EdgeS003G038082F02LogPositive
    q11EdgeS003G038082F02LogDown_exact q11EdgeS003G038082F02LogUp_exact q11EdgeS003G038082F02LogY_exact q11EdgeS003G038082F02LogH0_exact q11EdgeS003G038082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02LogDown = N3.frac (789920354813) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082F02LogUp = N3.frac (394960177407) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082F02LogY = N3.frac (-309591272963) (1889431982589) := rfl
  have hBridge7 : q11EdgeS003G038082F02LogH0 = N3.frac (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692) (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685) := rfl
  have hBridge8 : q11EdgeS003G038082F02LogP6 = N3.frac (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281) (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (789920354813 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 789920354812 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1889431982589 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1889431982588 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-309591272963 : Int) * 1 < (0 : Int) * 1889431982589 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 309591272962 rfl
  have hBridge16 : q11EdgeS003G038082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082F02LogY) = N3.frac (309591272963) (1889431982589) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-309591272963) (1889431982589))
  have hInt18 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-309591272963 : Int) * (10727208168748460026897497454436094865331752094903954702268742139858541721688953718856838553422393759517077677076997840069692 : Int) * (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) = (-3321050032301927854273117456437922700692685188364457321498269543203606512366528848156481464911814364239519374184018806273577434915337396 : Int) * 1889431982589 * 10630508988384676215515279528751160058103284309102641818205313779172042822993571721082137182447224413526457988610006457407685 := rfl
  have hBridge22 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0) = N3.frac (-3321050032301927854273117456437922700692685188364457321498269543203606512366528848156481464911814364239519374184018806273577434915337396) (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3321050032301927854273117456437922700692685188364457321498269543203606512366528848156481464911814364239519374184018806273577434915337396 : Int) * (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) = (-6642100064603855708546234912875845401385370376728914642996539086407213024733057696312962929823628728479038748368037612547154869830674792 : Int) * 1 * 20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) = N3.frac (-6642100064603855708546234912875845401385370376728914642996539086407213024733057696312962929823628728479038748368037612547154869830674792) (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3911167464355381778157435941951289675330463580803421500849354059957148170564472059002677931966225887180671601082368892770538786296293866110909602676229609485869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (309591272963 : Int) * (775290600712970342148194993732977463856439554536927426167946401457617529165990818498147913071669363900668047510241744057817649480517047281 : Int) * (3911167464355381778157435941951289675330463580803421500849354059957148170564472059002677931966225887180671601082368892770538786296293866110909602676229609485869 : Int) = (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 1889431982589 * 2070022895979612084509239784941539875977338354301641756673560459122376102629870978098900374105117464256385925108870938377825025929806096527826113521 := rfl
  have hBridge32 : ((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) = N3.frac (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603) (3911167464355381778157435941951289675330463580803421500849354059957148170564472059002677931966225887180671601082368892770538786296293866110909602676229609485869) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1889431982589 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-309591272963 : Int) * (-309591272963 : Int) * (3569953216830199199142921 : Int) = (95846756294850774799369 : Int) * 1889431982589 * 1889431982589 := rfl
  have hBridge37 : (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) = N3.frac (95846756294850774799369) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082F02LogY ^ 2) = (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogY) := pow_two q11EdgeS003G038082F02LogY
  have hBridge39 : (q11EdgeS003G038082F02LogY ^ 2) = N3.frac (95846756294850774799369) (3569953216830199199142921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3569953216830199199142921 - (95846756294850774799369 : Int) * 1) * (3569953216830199199142921 : Int) = (3474106460535348424343552 : Int) * 1 * 3569953216830199199142921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2)) = N3.frac (3474106460535348424343552) (3569953216830199199142921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3911167464355381778157435941951289675330463580803421500849354059957148170564472059002677931966225887180671601082368892770538786296293866110909602676229609485869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3569953216830199199142921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3806159725593675162226984558121915247600870006222880500051783271366225929010418430782837299883916328075747152027557618532710106650249972575390866122797825916928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3474106460535348424343552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 3569953216830199199142921 * (3806159725593675162226984558121915247600870006222880500051783271366225929010418430782837299883916328075747152027557618532710106650249972575390866122797825916928 : Int) = (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 3911167464355381778157435941951289675330463580803421500849354059957148170564472059002677931966225887180671601082368892770538786296293866110909602676229609485869 * (3474106460535348424343552 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))) = N3.frac (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603) (3806159725593675162226984558121915247600870006222880500051783271366225929010418430782837299883916328075747152027557618532710106650249972575390866122797825916928) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3806159725593675162226984558121915247600870006222880500051783271366225929010418430782837299883916328075747152027557618532710106650249972575390866122797825916928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * (1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 : Int) = (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 1 * 3806159725593675162226984558121915247600870006222880500051783271366225929010418430782837299883916328075747152027557618532710106650249972575390866122797825916928 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2)))) = N3.frac (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603) (1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS003G038082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G038082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((394960177407 : Int) * 1099511627776 - (789920354813 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (789920354813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (789920354813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (789920354813 : Int) = (1 : Int) * 1099511627776 * (789920354813 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) / q11EdgeS003G038082F02LogDown) = N3.frac (1) (789920354813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6642100064603855708546234912875845401385370376728914642996539086407213024733057696312962929823628728479038748368037612547154869830674792 : Int) * 1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 - (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465) * (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) = (-34613044132145041612333105926760782278197314642174130338363952848326228110936792469447606753034807483393340872952384298073612761492232060831999508323770329209941 : Int) * 20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 * 1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) = N3.frac (-34613044132145041612333105926760782278197314642174130338363952848326228110936792469447606753034807483393340872952384298073612761492232060831999508323770329209941) (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-34613044132145041612333105926760782278197314642174130338363952848326228110936792469447606753034807483393340872952384298073612761492232060831999508323770329209941 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) * (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Int) = (6258839172731680445314076861364256739516790660280579302782803152458892977931897636201087538709346141026051796617820385282757853246921480660070159751886062538969998682050861759 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogK : Rat) * L2.lo)) = N3.frac (6258839172731680445314076861364256739516790660280579302782803152458892977931897636201087538709346141026051796617820385282757853246921480660070159751886062538969998682050861759) (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6642100064603855708546234912875845401385370376728914642996539086407213024733057696312962929823628728479038748368037612547154869830674792 : Int) * 1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 + (240023203990977443610525340102536300347506444773952023858081723454818849547681877226011900265719985821456299914795504322721007174401808335146847963603 : Int) * 20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465) * (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) = (-34613044105742489173325587129602994866918321603948421413229230223937238530906719019202600258173498454164142432592191307446107285992921271647800591457617053213611 : Int) * 20085623673853843554467868042230829975815756907080139630069205727635873005969952612966587385144533634509498306426221681143894654994796465 * 1903079862796837581113492279060957623800435003111440250025891635683112964505209215391418649941958164037873576013778809266355053325124986287695433061398912958464 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) = N3.frac (-34613044105742489173325587129602994866918321603948421413229230223937238530906719019202600258173498454164142432592191307446107285992921271647800591457617053213611) (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (789920354813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34613044105742489173325587129602994866918321603948421413229230223937238530906719019202600258173498454164142432592191307446107285992921271647800591457617053213611 : Int) * 789920354813 + (1 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) * (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) = (-34613044105609982912642375924456872799066712062886177347686991026913605977715972971780571213594127592043302350887143787864716424541617590501015023917365289542571 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 * 789920354813 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) / q11EdgeS003G038082F02LogDown)) = N3.frac (-34613044105609982912642375924456872799066712062886177347686991026913605977715972971780571213594127592043302350887143787864716424541617590501015023917365289542571) (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34613044105609982912642375924456872799066712062886177347686991026913605977715972971780571213594127592043302350887143787864716424541617590501015023917365289542571 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520) * (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Int) = (6258839173237796524648604391358707114385885756030047464122030474985219504611469545103825949748309695896326886850655754494323091634113322603414888680849044924538355083339556161 : Int) * 104669392453826066961242075348352669309023925171129213751424039962571213047786506846528025746807699022083046680757834509649527932881874245823248818376940212715520 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) / q11EdgeS003G038082F02LogDown)) + ((q11EdgeS003G038082F02LogK : Rat) * L2.hi)) = N3.frac (6258839173237796524648604391358707114385885756030047464122030474985219504611469545103825949748309695896326886850655754494323091634113322603414888680849044924538355083339556161) (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3447020235309 : Int) * 1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 ≤ (6258839172731680445314076861364256739516790660280579302782803152458892977931897636201087538709346141026051796617820385282757853246921480660070159751886062538969998682050861759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268832797512247094208487867457102353372626875282859781596966850486833986593254896287889263086637516535396119117784334930014237298051955967019407706061891730317686661640617984 rfl
  have hInt115 : (6258839172731680445314076861364256739516790660280579302782803152458892977931897636201087538709346141026051796617820385282757853246921480660070159751886062538969998682050861759 : Int) * 1099511627776 < ((3447020235309 : Int)+1) * 1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 727577428428954439323503620968203381433890252157196327858600317988721682195397654343214743619747123625794804205996383103767347115130765091315874016520738669682313338359382015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogK : Rat) * L2.lo))) = N3.frac (3447020235309) 1099511627776 := root129_rdn_cert (3447020235309 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3447020235589 : Int)-1) * 1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 < (6258839173237796524648604391358707114385885756030047464122030474985219504611469545103825949748309695896326886850655754494323091634113322603414888680849044924538355083339556161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750893992630538582865658515568953985990665079886830756509158808951204319052689655580456967360979890373224157417012987423735270734746855285041641509387207828159532710479527935 rfl
  have hInt119 : (6258839173237796524648604391358707114385885756030047464122030474985219504611469545103825949748309695896326886850655754494323091634113322603414888680849044924538355083339556161 : Int) * 1099511627776 ≤ (3447020235589 : Int) * 1996410225941201533531991488425305734806517127440056109455567168475555668788652550631104006706384640161190923323780718033781584413182721058335281722582630400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245516233310662950666332972856351748815852047553225352946408359524351349735962895050647039345404749787966765906767730610046313678435865773293640213195422571840467289520472064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) / q11EdgeS003G038082F02LogDown)) + ((q11EdgeS003G038082F02LogK : Rat) * L2.hi))) = N3.frac (3447020235589) 1099511627776 := root129_rup_cert (3447020235589 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082F02LogPositive.lo = N3.frac (3447020235309) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082F02LogPositive.hi = N3.frac (3447020235589) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3447020235309 : Int) * 1099511627776 = (3447020235309 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogK : Rat) * L2.lo))) = q11EdgeS003G038082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3447020235589 : Int) * 1099511627776 = (3447020235589 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082F02LogY * q11EdgeS003G038082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F02LogY) * q11EdgeS003G038082F02LogP6) / ((1 : Rat) - (q11EdgeS003G038082F02LogY ^ 2))))) + ((q11EdgeS003G038082F02LogUp - q11EdgeS003G038082F02LogDown) / q11EdgeS003G038082F02LogDown)) + ((q11EdgeS003G038082F02LogK : Rat) * L2.hi))) = q11EdgeS003G038082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082F02LogValue : QI := ⟨((3447020235309 : Rat) / 1099511627776), ((3447020235589 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082F02LogValue_exact : logI q11EdgeS003G038082F02LogArgument = q11EdgeS003G038082F02LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082F02LogArgument q11EdgeS003G038082F02LogK q11EdgeS003G038082F02LogPositive q11EdgeS003G038082F02LogValue q11EdgeS003G038082F02LogK_exact q11EdgeS003G038082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02LogArgument = N3.frac (643285337573056841688432356602147383881173961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (643285337573056841688432356602147383881173961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643285337573056841688432356602147383881173960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F02LogPositive.lo = N3.frac (3447020235309) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082F02LogPositive.hi = N3.frac (3447020235589) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082F02LogValue.lo = N3.frac (3447020235309) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082F02LogValue.hi = N3.frac (3447020235589) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3447020235309 : Int) * 1099511627776 = (3447020235309 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082F02LogPositive.lo = q11EdgeS003G038082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3447020235589 : Int) * 1099511627776 = (3447020235589 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082F02LogPositive.hi = q11EdgeS003G038082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082F02AtanMagnitude : Rat := ((25212853139553263122781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082F02AtanReduced : Rat := ((2756333458850000000000 : Rat) / 25212853139553263122781)
def q11EdgeS003G038082F02AtanRatio : Rat := ((2756333458850000000000 : Rat) / 25212853139553263122781)
def q11EdgeS003G038082F02AtanDown : Rat := ((120201417557 : Rat) / 1099511627776)
def q11EdgeS003G038082F02AtanUp : Rat := ((60100708779 : Rat) / 549755813888)
def q11EdgeS003G038082F02AtanIndex : Nat := 0
theorem q11EdgeS003G038082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082F02AtanArgument = q11EdgeS003G038082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082F02AtanArgument = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (25212853139553263122781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25212853139553263122781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082F02AtanMagnitude = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25212853139553263122781 : Int) * 2756333458850000000000 = (25212853139553263122781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082F02AtanArgument = q11EdgeS003G038082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082F02AtanMagnitude = q11EdgeS003G038082F02AtanReduced := by
  have hBridge1 : q11EdgeS003G038082F02AtanMagnitude = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (25212853139553263122781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22456519680703263122780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (25212853139553263122781 : Int) = (2756333458850000000000 : Int) * 1 * (25212853139553263122781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082F02AtanMagnitude) = N3.frac (2756333458850000000000) (25212853139553263122781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082F02AtanReduced = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hInt14 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 25212853139553263122781 = (2756333458850000000000 : Int) * 25212853139553263122781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082F02AtanMagnitude) = q11EdgeS003G038082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082F02AtanIndex_exact : atIdx q11EdgeS003G038082F02AtanReduced = q11EdgeS003G038082F02AtanIndex := by
  have hBridge1 : q11EdgeS003G038082F02AtanReduced = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (25212853139553263122781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25212853139553263122780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2756333458850000000000 : Int) * 8 < (1 : Int) * 25212853139553263122781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3162185468753263122780 rfl
  have hBridge13 : q11EdgeS003G038082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G038082F02AtanIndex]
theorem q11EdgeS003G038082F02AtanRatio_exact : (q11EdgeS003G038082F02AtanReduced - (q11EdgeS003G038082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082F02AtanReduced * ((q11EdgeS003G038082F02AtanIndex : Rat) / 4)) = q11EdgeS003G038082F02AtanRatio := by
  have hBridge1 : q11EdgeS003G038082F02AtanReduced = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G038082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G038082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G038082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 1 - (0 : Int) * 25212853139553263122781) * (25212853139553263122781 : Int) = (2756333458850000000000 : Int) * 25212853139553263122781 * 1 := rfl
  have hBridge16 : (q11EdgeS003G038082F02AtanReduced - ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (2756333458850000000000) (25212853139553263122781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 25212853139553263122781 * 1 := rfl
  have hBridge22 : (q11EdgeS003G038082F02AtanReduced * ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082F02AtanReduced * ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2756333458850000000000 : Int) * 1 * (25212853139553263122781 : Int) = (2756333458850000000000 : Int) * 25212853139553263122781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F02AtanReduced - ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F02AtanReduced * ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2756333458850000000000) (25212853139553263122781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082F02AtanRatio = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hInt35 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (25212853139553263122781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2756333458850000000000 : Int) * 25212853139553263122781 = (2756333458850000000000 : Int) * 25212853139553263122781 := rfl
  have hBridge38 : ((q11EdgeS003G038082F02AtanReduced - ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F02AtanReduced * ((q11EdgeS003G038082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082F02AtanDown_exact : rdn q11EdgeS003G038082F02AtanRatio = q11EdgeS003G038082F02AtanDown := by
  have hBridge1 : q11EdgeS003G038082F02AtanRatio = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hInt2 : 0 < (25212853139553263122781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (120201417557 : Int) * 25212853139553263122781 ≤ (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2855639954311259933983 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 < ((120201417557 : Int)+1) * 25212853139553263122781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22357213185242003188797 rfl
  have hBridge5 : (rdn q11EdgeS003G038082F02AtanRatio) = N3.frac (120201417557) 1099511627776 := root129_rdn_cert (120201417557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120201417557 : Int) * 1099511627776 = (120201417557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082F02AtanRatio) = q11EdgeS003G038082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082F02AtanUp_exact : rup q11EdgeS003G038082F02AtanRatio = q11EdgeS003G038082F02AtanUp := by
  have hBridge1 : q11EdgeS003G038082F02AtanRatio = N3.frac (2756333458850000000000) (25212853139553263122781) := rfl
  have hInt2 : 0 < (25212853139553263122781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((120201417558 : Int)-1) * 25212853139553263122781 < (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2855639954311259933982 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 ≤ (120201417558 : Int) * 25212853139553263122781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22357213185242003188798 rfl
  have hBridge5 : (rup q11EdgeS003G038082F02AtanRatio) = N3.frac (120201417558) 1099511627776 := root129_rup_cert (120201417558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F02AtanUp = N3.frac (60100708779) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (120201417558 : Int) * 549755813888 = (60100708779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082F02AtanRatio) = q11EdgeS003G038082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082F02AtanH0 : Rat := ((8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G038082F02AtanH1 : Rat := ((2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G038082F02AtanH2 : Rat := ((1214068643882926544913023545182658972495489015836186490612551014645977867213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082F02AtanH3 : Rat := ((143356853120667609792533685402660497599270847204239 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082F02AtanH4 : Rat := ((13168148588716510511133695 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F02AtanP1 : Rat := ((14448380782712267848249 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082F02AtanP2 : Rat := ((208755707242249165705062013389085260492366001 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082F02AtanP3 : Rat := ((3016181948800421042635686473408946131501116173071891963823234982249 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082F02AtanP4 : Rat := ((43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082F02AtanP5 : Rat := ((629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082F02AtanP6 : Rat := ((9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082F02AtanH6_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 6 0 = q11EdgeS003G038082F02AtanH6 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082F02AtanH5_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 5 1 = q11EdgeS003G038082F02AtanH5 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14448380782712267848249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH6)) = q11EdgeS003G038082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 5 0 q11EdgeS003G038082F02AtanH6 q11EdgeS003G038082F02AtanH5 q11EdgeS003G038082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b1c990dae6c0cc3 : q11EdgeS003G038082F02AtanH4 = N3.frac (13168148588716510511133695) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanH4_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 4 2 = q11EdgeS003G038082F02AtanH4 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH4 = N3.frac (13168148588716510511133695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b1c990dae6c0cc3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14448380782712267848249 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14448380782712267848249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH5) = N3.frac (-14448380782712267848249) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14448380782712267848249 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13168148588716510511133695 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH5)) = N3.frac (13168148588716510511133695) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13168148588716510511133695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13168148588716510511133695 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH5)) = q11EdgeS003G038082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 4 1 q11EdgeS003G038082F02AtanH5 q11EdgeS003G038082F02AtanH4 q11EdgeS003G038082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b4815b0e3adbd591 : q11EdgeS003G038082F02AtanH3 = N3.frac (143356853120667609792533685402660497599270847204239) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanH3_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 3 3 = q11EdgeS003G038082F02AtanH3 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH3 = N3.frac (143356853120667609792533685402660497599270847204239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4815b0e3adbd591
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH4 = N3.frac (13168148588716510511133695) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2b1c990dae6c0cc3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14448380782712267848249 : Int) * (13168148588716510511133695 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-190258425013111301375873290893074478095210650055 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH4) = N3.frac (-190258425013111301375873290893074478095210650055) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-190258425013111301375873290893074478095210650055 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143356853120667609792533685402660497599270847204239 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH4)) = N3.frac (143356853120667609792533685402660497599270847204239) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143356853120667609792533685402660497599270847204239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143356853120667609792533685402660497599270847204239 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH4)) = q11EdgeS003G038082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 3 2 q11EdgeS003G038082F02AtanH4 q11EdgeS003G038082F02AtanH3 q11EdgeS003G038082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_08239ecfaccc9d24 : q11EdgeS003G038082F02AtanH2 = N3.frac (1214068643882926544913023545182658972495489015836186490612551014645977867213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanH2_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 2 4 = q11EdgeS003G038082F02AtanH2 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH2 = N3.frac (1214068643882926544913023545182658972495489015836186490612551014645977867213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08239ecfaccc9d24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH3 = N3.frac (143356853120667609792533685402660497599270847204239) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b4815b0e3adbd591
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14448380782712267848249 : Int) * (143356853120667609792533685402660497599270847204239 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2071274401698759097640324566436711794591464939723489473144416569961527511 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH3) = N3.frac (-2071274401698759097640324566436711794591464939723489473144416569961527511) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2071274401698759097640324566436711794591464939723489473144416569961527511 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1214068643882926544913023545182658972495489015836186490612551014645977867213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH3)) = N3.frac (1214068643882926544913023545182658972495489015836186490612551014645977867213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1214068643882926544913023545182658972495489015836186490612551014645977867213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1214068643882926544913023545182658972495489015836186490612551014645977867213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH3)) = q11EdgeS003G038082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 2 3 q11EdgeS003G038082F02AtanH3 q11EdgeS003G038082F02AtanH2 q11EdgeS003G038082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_851b3a5cd435f130 : q11EdgeS003G038082F02AtanH1 = N3.frac (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanH1_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 1 5 = q11EdgeS003G038082F02AtanH1 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH1 = N3.frac (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_851b3a5cd435f130
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH2 = N3.frac (1214068643882926544913023545182658972495489015836186490612551014645977867213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_08239ecfaccc9d24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14448380782712267848249 : Int) * (1214068643882926544913023545182658972495489015836186490612551014645977867213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-17541326063171619810044062798144761915247616214107385786303060725144031499392289440548281756560037 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH2) = N3.frac (-17541326063171619810044062798144761915247616214107385786303060725144031499392289440548281756560037) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-17541326063171619810044062798144761915247616214107385786303060725144031499392289440548281756560037 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH2)) = N3.frac (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH2)) = q11EdgeS003G038082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 1 4 q11EdgeS003G038082F02AtanH2 q11EdgeS003G038082F02AtanH1 q11EdgeS003G038082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ccc30b22ab58a7c6 : q11EdgeS003G038082F02AtanH0 = N3.frac (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanH0_exact : hsum (-q11EdgeS003G038082F02AtanDown ^ 2) 0 6 = q11EdgeS003G038082F02AtanH0 := by
  have hBridge1 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge8 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (-14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F02AtanH0 = N3.frac (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccc30b22ab58a7c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F02AtanH1 = N3.frac (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_851b3a5cd435f130
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14448380782712267848249 : Int) * (2449523700425479525356206007827687930450876107107826563502529996309519751777247545835972928655185243 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-35391651160025740572628072975229978550273584673986608411105634288070027302566753330706080089682240007403843612308108189507 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH1) = N3.frac (-35391651160025740572628072975229978550273584673986608411105634288070027302566753330706080089682240007403843612308108189507) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-35391651160025740572628072975229978550273584673986608411105634288070027302566753330706080089682240007403843612308108189507 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH1)) = N3.frac (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F02AtanDown ^ 2)) * q11EdgeS003G038082F02AtanH1)) = q11EdgeS003G038082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F02AtanDown ^ 2) 0 5 q11EdgeS003G038082F02AtanH1 q11EdgeS003G038082F02AtanH0 q11EdgeS003G038082F02AtanH1_exact hBridge33
theorem q11EdgeS003G038082F02AtanP0_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F02AtanP0 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0e5d2052650e0376 : q11EdgeS003G038082F02AtanP1 = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP1_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F02AtanP1 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP1 = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e5d2052650e0376
  have hBridge2 : q11EdgeS003G038082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP0 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14448380782712267848249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14448380782712267848249 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP0 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 0 q11EdgeS003G038082F02AtanP0 q11EdgeS003G038082F02AtanP1 q11EdgeS003G038082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1863fa1830f08cc2 : q11EdgeS003G038082F02AtanP2 = N3.frac (208755707242249165705062013389085260492366001) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP2_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F02AtanP2 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP2 = N3.frac (208755707242249165705062013389085260492366001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1863fa1830f08cc2
  have hBridge2 : q11EdgeS003G038082F02AtanP1 = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e5d2052650e0376
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14448380782712267848249 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (208755707242249165705062013389085260492366001 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP1 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (208755707242249165705062013389085260492366001) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208755707242249165705062013389085260492366001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (208755707242249165705062013389085260492366001 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP1 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 1 q11EdgeS003G038082F02AtanP1 q11EdgeS003G038082F02AtanP2 q11EdgeS003G038082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_359cbca44f66aa62 : q11EdgeS003G038082F02AtanP3 = N3.frac (3016181948800421042635686473408946131501116173071891963823234982249) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP3_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F02AtanP3 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP3 = N3.frac (3016181948800421042635686473408946131501116173071891963823234982249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_359cbca44f66aa62
  have hBridge2 : q11EdgeS003G038082F02AtanP2 = N3.frac (208755707242249165705062013389085260492366001) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1863fa1830f08cc2
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208755707242249165705062013389085260492366001 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3016181948800421042635686473408946131501116173071891963823234982249 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP2 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (3016181948800421042635686473408946131501116173071891963823234982249) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3016181948800421042635686473408946131501116173071891963823234982249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3016181948800421042635686473408946131501116173071891963823234982249 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP2 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 2 q11EdgeS003G038082F02AtanP2 q11EdgeS003G038082F02AtanP3 q11EdgeS003G038082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3d47018d02f4938b : q11EdgeS003G038082F02AtanP4 = N3.frac (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP4_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F02AtanP4 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP4 = N3.frac (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d47018d02f4938b
  have hBridge2 : q11EdgeS003G038082F02AtanP3 = N3.frac (3016181948800421042635686473408946131501116173071891963823234982249) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_359cbca44f66aa62
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3016181948800421042635686473408946131501116173071891963823234982249 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP3 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP3 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 3 q11EdgeS003G038082F02AtanP3 q11EdgeS003G038082F02AtanP4 q11EdgeS003G038082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3458d18c62cbdd96 : q11EdgeS003G038082F02AtanP5 = N3.frac (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP5_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F02AtanP5 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP5 = N3.frac (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3458d18c62cbdd96
  have hBridge2 : q11EdgeS003G038082F02AtanP4 = N3.frac (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d47018d02f4938b
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43578945306211640772525406452562512805287956943472362367419557528052333270914798940732001 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP4 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP4 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 4 q11EdgeS003G038082F02AtanP4 q11EdgeS003G038082F02AtanP5 q11EdgeS003G038082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f17cfaa4455d544d : q11EdgeS003G038082F02AtanP6 = N3.frac (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanP6_exact : (q11EdgeS003G038082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F02AtanP6 := by
  have hBridge1 : q11EdgeS003G038082F02AtanP6 = N3.frac (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f17cfaa4455d544d
  have hBridge2 : q11EdgeS003G038082F02AtanP5 = N3.frac (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3458d18c62cbdd96
  have hBridge3 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (120201417557 : Int) * (120201417557 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14448380782712267848249 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F02AtanDown ^ 2) = (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanDown) := pow_two q11EdgeS003G038082F02AtanDown
  have hBridge10 : (q11EdgeS003G038082F02AtanDown ^ 2) = N3.frac (14448380782712267848249) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (629645195893137257364659939982785432001202266366092502578525176389097489704850085449404516078130428833246116249 : Int) * (14448380782712267848249 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F02AtanP5 * (q11EdgeS003G038082F02AtanDown ^ 2)) = N3.frac (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F02AtanP5 * (q11EdgeS003G038082F02AtanDown ^ 2)) = q11EdgeS003G038082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F02AtanDown ^ 2) 5 q11EdgeS003G038082F02AtanP5 q11EdgeS003G038082F02AtanP6 q11EdgeS003G038082F02AtanP5_exact hBridge19
def q11EdgeS003G038082F02AtanSeries : QI := ⟨((1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Rat) / (3465 * 2 ^ 520)), ((1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G038082F02AtanShifted : QI := ⟨((1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Rat) / (3465 * 2 ^ 520)), ((1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G038082F02AtanPositive : QI := ⟨((331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Rat) / (66089630126953125 * 2 ^ 520)), ((331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G038082F02AtanValue : QI := ⟨((1607382863063 : Rat) / 1099511627776), ((1607382863065 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18c000055352604c : q11EdgeS003G038082F02AtanSeries.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4201127e2badbb9d : q11EdgeS003G038082F02AtanSeries.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanSeries_exact : atser q11EdgeS003G038082F02AtanRatio = q11EdgeS003G038082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082F02AtanRatio q11EdgeS003G038082F02AtanDown q11EdgeS003G038082F02AtanUp q11EdgeS003G038082F02AtanH0 q11EdgeS003G038082F02AtanP6 q11EdgeS003G038082F02AtanSeries
    q11EdgeS003G038082F02AtanDown_exact q11EdgeS003G038082F02AtanUp_exact q11EdgeS003G038082F02AtanH0_exact q11EdgeS003G038082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02AtanDown = N3.frac (120201417557) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082F02AtanUp = N3.frac (60100708779) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082F02AtanH0 = N3.frac (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ccc30b22ab58a7c6
  have hBridge7 : q11EdgeS003G038082F02AtanP6 = N3.frac (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f17cfaa4455d544d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (120201417557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 120201417557 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (120201417557 : Int) * (8912104176411112522585131858015206166002156987479272863547129036125273982985787986061015069025995345918000647273261956358333 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1071247555420275726022167027545189033615066329414661298353967541419852995389903215309194167991262843862228251285489633897670696049452481 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) = N3.frac (1071247555420275726022167027545189033615066329414661298353967541419852995389903215309194167991262843862228251285489633897670696049452481) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (120201417557 : Int) * (9097353548269505703834865608861690110342886688011656134935447455749093936118534475373395043909440837269044953600017365572511345098001 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1093514792519198409876647857225763052414062727230425865158476454869130120439800646321257391161673047774964160018279377721632552553244543287003557 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) = N3.frac (1093514792519198409876647857225763052414062727230425865158476454869130120439800646321257391161673047774964160018279377721632552553244543287003557) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1093514792519198409876647857225763052414062727230425865158476454869130120439800646321257391161673047774964160018279377721632552553244543287003557 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (84116522501476800759742142863520234801081748248494297319882804220702316956907742024712107012436388290381858462944567517048657888711118714384889 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat)) = N3.frac (84116522501476800759742142863520234801081748248494297319882804220702316956907742024712107012436388290381858462944567517048657888711118714384889) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((1071247555420275726022167027545189033615066329414661298353967541419852995389903215309194167991262843862228251285489633897670696049452481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (84116522501476800759742142863520234801081748248494297319882804220702316956907742024712107012436388290381858462944567517048657888711118714384889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) - ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat))) = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((1071247555420275726022167027545189033615066329414661298353967541419852995389903215309194167991262843862228251285489633897670696049452481 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (84116522501476800759742142863520234801081748248494297319882804220702316956907742024712107012436388290381858462944567517048657888711118714384889 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1295058828946916185931608109078219175427499296888966811983352852188420085860073118714284713132871104863484125651004881529643640788200646838292866029044192863041 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) + ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat))) = N3.frac (1295058828946916185931608109078219175427499296888966811983352852188420085860073118714284713132871104863484125651004881529643640788200646838292866029044192863041) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((60100708779 : Int) * 1099511627776 - (120201417557 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082F02AtanUp - q11EdgeS003G038082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((1295058828946916185931608109078219175427499296888966811983352852188420085860073118714284713132871104863484125651004881529643640788200646838292866029044192863041 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) + ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F02AtanUp - q11EdgeS003G038082F02AtanDown)) = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082F02AtanSeries.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18c000055352604c
  have hBridge52 : q11EdgeS003G038082F02AtanSeries.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4201127e2badbb9d
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) - ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat))) = q11EdgeS003G038082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanH0) + ((q11EdgeS003G038082F02AtanDown * q11EdgeS003G038082F02AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F02AtanUp - q11EdgeS003G038082F02AtanDown)) = q11EdgeS003G038082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b47a8e864144e014 : q11EdgeS003G038082F02AtanShifted.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_359e3f6fc2f8ee83 : q11EdgeS003G038082F02AtanShifted.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanShifted_exact : atanS q11EdgeS003G038082F02AtanReduced = q11EdgeS003G038082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082F02AtanReduced q11EdgeS003G038082F02AtanRatio q11EdgeS003G038082F02AtanIndex q11EdgeS003G038082F02AtanSeries q11EdgeS003G038082F02AtanShifted
    q11EdgeS003G038082F02AtanIndex_exact q11EdgeS003G038082F02AtanRatio_exact q11EdgeS003G038082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02AtanSeries.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18c000055352604c
  have hBridge5 : q11EdgeS003G038082F02AtanSeries.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4201127e2badbb9d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G038082F02AtanSeries.lo) = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * 1) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * 1 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G038082F02AtanSeries.hi) = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G038082F02AtanShifted.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b47a8e864144e014
  have hBridge17 : q11EdgeS003G038082F02AtanShifted.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_359e3f6fc2f8ee83
  have hInt18 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G038082F02AtanSeries.lo) = q11EdgeS003G038082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G038082F02AtanSeries.hi) = q11EdgeS003G038082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G038082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f662831e8f77e7bc : q11EdgeS003G038082F02AtanPositive.lo = N3.frac (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22697d4e79691781 : q11EdgeS003G038082F02AtanPositive.hi = N3.frac (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F02AtanPositive_exact : atanP q11EdgeS003G038082F02AtanMagnitude = q11EdgeS003G038082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082F02AtanMagnitude q11EdgeS003G038082F02AtanReduced q11EdgeS003G038082F02AtanShifted q11EdgeS003G038082F02AtanPositive
    q11EdgeS003G038082F02AtanReduced_exact q11EdgeS003G038082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02AtanMagnitude = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (25212853139553263122781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22456519680703263122780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082F02AtanShifted.lo = N3.frac (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b47a8e864144e014
  have hBridge24 : q11EdgeS003G038082F02AtanShifted.hi = N3.frac (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_359e3f6fc2f8ee83
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1295058828957733044658453022159956409828732618138385704547686977226147064725175031789295201006587965510599125331073681845979314736533374074021599937630488322881 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Int) * 100000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F02AtanShifted.hi) = N3.frac (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) - (1295058828946333258430672874848954162377455101661795315467990786707993298026823651657773342480639849961887941480152535250495434935307499639124097976353505582271 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Int) * 200000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F02AtanShifted.lo) = N3.frac (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082F02AtanPositive.lo = N3.frac (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f662831e8f77e7bc
  have hBridge46 : q11EdgeS003G038082F02AtanPositive.hi = N3.frac (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22697d4e79691781
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F02AtanShifted.hi) = q11EdgeS003G038082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F02AtanShifted.lo) = q11EdgeS003G038082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082F02AtanValue_exact : atanI q11EdgeS003G038082F02AtanArgument = q11EdgeS003G038082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082F02AtanArgument q11EdgeS003G038082F02AtanMagnitude q11EdgeS003G038082F02AtanPositive q11EdgeS003G038082F02AtanValue
    q11EdgeS003G038082F02AtanMagnitude_exact q11EdgeS003G038082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02AtanArgument = N3.frac (25212853139553263122781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (25212853139553263122781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25212853139553263122781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F02AtanPositive.lo = N3.frac (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f662831e8f77e7bc
  have hBridge10 : q11EdgeS003G038082F02AtanPositive.hi = N3.frac (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22697d4e79691781
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1607382863063 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31870110132153049829570514530855847654257488136418430756996497628833628653265930954492806434790515384224392121043778553389059314823226290887877335873760172316365288441380864 rfl
  have hInt13 : (331627528184995520236489906650317921559200060018709364765633013366979085789073799995417049538638668416958072025110230371394926227751668128635276866140050284318975935613995139 : Int) * 1099511627776 < ((1607382863063 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 194975858995049581762343531459296773594355805654365959154195594180228443437578015698917810963394642706332055088996134367549696563806631447707789626069996627683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS003G038082F02AtanPositive.lo) = N3.frac (1607382863063) 1099511627776 := root129_rdn_cert (1607382863063 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1607382863065 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44094987123665237020660358325199963075343242016944335414367777905110936746236648177310050881151001834936334763084036989066745793288360233834699332080590980452188709084725247 rfl
  have hInt17 : (331627528185212953904383248802758634566312720086241579079603439426809658867367236424378166832037149997696575609745983939624119135059380251888986109577331476481230698646370173 : Int) * 1099511627776 ≤ (1607382863065 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 182750982003537394571253687664952658173270051773840054496824313903951135344607298476100566517034156255620112446955875931872010085341497504760967629863165819547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS003G038082F02AtanPositive.hi) = N3.frac (1607382863065) 1099511627776 := root129_rup_cert (1607382863065 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082F02AtanValue.lo = N3.frac (1607382863063) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082F02AtanValue.hi = N3.frac (1607382863065) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1607382863063 : Int) * 1099511627776 = (1607382863063 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082F02AtanPositive.lo) = q11EdgeS003G038082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1607382863065 : Int) * 1099511627776 = (1607382863065 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082F02AtanPositive.hi) = q11EdgeS003G038082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082F02 : EV := ⟨⟨((3811761943235 : Rat) / 1099511627776), ((119117560747 : Rat) / 34359738368)⟩, ⟨((3447020235309 : Rat) / 2199023255552), ((3447020235589 : Rat) / 2199023255552)⟩, ⟨((1607382863063 : Rat) / 1099511627776), ((1607382863065 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082F02AtU_exact : edge q11EdgeS003G038082F02U q11EdgeS003G038082Y = q11EdgeS003G038082F02 := by
  refine q11Edge082_exact q11EdgeS003G038082F02U q11EdgeS003G038082Y q11EdgeS003G038082F02LogArgument q11EdgeS003G038082F02AtanArgument q11EdgeS003G038082F02LogValue q11EdgeS003G038082F02AtanValue q11EdgeS003G038082F02
    q11EdgeS003G038082F02LogArgument_exact q11EdgeS003G038082F02AtanArgument_exact q11EdgeS003G038082F02LogValue_exact q11EdgeS003G038082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F02U = N3.frac (25212853139553263122781) (5289749399758814845000) := rfl
  have hBridge5 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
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
  have hInt17 : 0 < (5289749399758814845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5289749399758814844999 rfl
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (25212853139553263122781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25212853139553263122781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082F02LogValue.lo = N3.frac (3447020235309) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082F02LogValue.hi = N3.frac (3447020235589) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3447020235309 : Int) * (2199023255552 : Int) = (3447020235309 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) = N3.frac (3447020235309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3447020235589 : Int) * (2199023255552 : Int) = (3447020235589 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) = N3.frac (3447020235589) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082F02AtanValue.lo = N3.frac (1607382863063) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082F02AtanValue.hi = N3.frac (1607382863065) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3447020235309 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1247996979757 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) - (1 : Rat)) = N3.frac (1247996979757) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (25212853139553263122781 : Int) * (1247996979757 : Int) * (11632281946111866904061086269440000 : Int) = (31465564569219267613464614262544217 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) - (1 : Rat))) = N3.frac (31465564569219267613464614262544217) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1607382863063 : Int) * (9087720270399896018797723648 : Int) = (6922629947879147961652421875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.lo) = N3.frac (6922629947879147961652421875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((31465564569219267613464614262544217 : Int) * 9087720270399896018797723648 + (6922629947879147961652421875 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (40326530902504577004379714262544217 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.lo)) = N3.frac (40326530902504577004379714262544217) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3447020235589 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1247996980037 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) - (1 : Rat)) = N3.frac (1247996980037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (25212853139553263122781 : Int) * (1247996980037 : Int) * (11632281946111866904061086269440000 : Int) = (31465564576278866492539527936922897 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) - (1 : Rat))) = N3.frac (31465564576278866492539527936922897) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1607382863065 : Int) * (9087720270399896018797723648 : Int) = (6922629947887761503711328125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.hi) = N3.frac (6922629947887761503711328125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((31465564576278866492539527936922897 : Int) * 9087720270399896018797723648 + (6922629947887761503711328125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (40326530909575201217290027936922897 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.hi)) = N3.frac (40326530909575201217290027936922897) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3811761943235 : Int) * 11632281946111866904061086269440000 ≤ (40326530902504577004379714262544217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3196474458307998458164265606971392 rfl
  have hInt80 : (40326530902504577004379714262544217 : Int) * 1099511627776 < ((3811761943235 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8435807487803868445896820662468607 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.lo))) = N3.frac (3811761943235) 1099511627776 := root129_rdn_cert (3811761943235 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3811761943904 : Int)-1) * 11632281946111866904061086269440000 < (40326530909575201217290027936922897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7065672184998688960212709851267071 rfl
  have hInt84 : (40326530909575201217290027936922897 : Int) * 1099511627776 ≤ (3811761943904 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4566609761113177943848376418172928 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.hi))) = N3.frac (3811761943904) 1099511627776 := root129_rup_cert (3811761943904 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082F02.g.lo = N3.frac (3811761943235) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3811761943235 : Int) * 1099511627776 = (3811761943235 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.lo))) = q11EdgeS003G038082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082F02.g.hi = N3.frac (119117560747) (34359738368) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3811761943904 : Int) * 34359738368 = (119117560747 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F02AtanValue.hi))) = q11EdgeS003G038082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082F02.l.lo = N3.frac (3447020235309) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3447020235309 : Int) * 2199023255552 = (3447020235309 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.lo) = q11EdgeS003G038082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082F02.l.hi = N3.frac (3447020235589) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3447020235589 : Int) * 2199023255552 = (3447020235589 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F02LogValue.hi) = q11EdgeS003G038082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082F02.a.lo = N3.frac (1607382863063) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1607382863063 : Int) * 1099511627776 = (1607382863063 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082F02AtanValue.lo = q11EdgeS003G038082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082F02.a.hi = N3.frac (1607382863065) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1607382863065 : Int) * 1099511627776 = (1607382863065 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082F02AtanValue.hi = q11EdgeS003G038082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082F02_exact : edge (q11EdgeS003G038082X + frequencyEdge 2) q11EdgeS003G038082Y = q11EdgeS003G038082F02 := by
  rw [q11EdgeS003G038082F02U_exact]
  exact q11EdgeS003G038082F02AtU_exact

end Li2Lean.P0.Q11Data
end
