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
def q11EdgeS003G038082F03U : Rat := ((30502602539312077967781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082F03LogArgument : Rat := ((938006135807623631589225274249892318874063961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082F03AtanArgument : Rat := ((30502602539312077967781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082F03U_exact : q11EdgeS003G038082X + frequencyEdge 3 = q11EdgeS003G038082F03U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 2 + (7 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (30502602539312077967781 : Int) * 5289749399758814845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G038082X + frequencyEdge 3) = N3.frac (30502602539312077967781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082F03U = N3.frac (30502602539312077967781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (30502602539312077967781 : Int) * 5289749399758814845000 = (30502602539312077967781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X + frequencyEdge 3) = q11EdgeS003G038082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082F03LogArgument_exact : q11EdgeS003G038082F03U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082F03LogArgument := by
  have hBridge1 : q11EdgeS003G038082F03U = N3.frac (30502602539312077967781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30502602539312077967781 : Int) * (30502602539312077967781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (930408761671247626945902774249892318874063961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082F03U * q11EdgeS003G038082F03U) = N3.frac (930408761671247626945902774249892318874063961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03U ^ 2) = (q11EdgeS003G038082F03U * q11EdgeS003G038082F03U) := pow_two q11EdgeS003G038082F03U
  have hBridge8 : (q11EdgeS003G038082F03U ^ 2) = N3.frac (930408761671247626945902774249892318874063961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((930408761671247626945902774249892318874063961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082F03U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082F03LogArgument = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 = (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082F03U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082F03AtanArgument_exact : q11EdgeS003G038082F03U / q11EdgeS003G038082Y = q11EdgeS003G038082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G038082F03U = N3.frac (30502602539312077967781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30502602539312077967781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (30502602539312077967781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082F03U / q11EdgeS003G038082Y) = N3.frac (30502602539312077967781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082F03AtanArgument = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (30502602539312077967781 : Int) * 2756333458850000000000 = (30502602539312077967781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082F03U / q11EdgeS003G038082Y) = q11EdgeS003G038082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082F03LogK : Int := 5
def q11EdgeS003G038082F03LogDown : Rat := ((1151821899765 : Rat) / 1099511627776)
def q11EdgeS003G038082F03LogUp : Rat := ((575910949883 : Rat) / 549755813888)
def q11EdgeS003G038082F03LogY : Rat := ((52310271989 : Rat) / 2251333527541)
theorem q11EdgeS003G038082F03LogK_exact : logRed q11EdgeS003G038082F03LogArgument = q11EdgeS003G038082F03LogK := by
  have hBridge1 : q11EdgeS003G038082F03LogArgument = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3581333040561046070871269300546429391641641 : Int) * 938006135807623631589225274249892318874063961 + (-120054983605845673729727007089906911876234281 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082F03LogArgument.num = (938006135807623631589225274249892318874063961 : Int) ∧ q11EdgeS003G038082F03LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (3581333040561046070871269300546429391641641) (-120054983605845673729727007089906911876234281) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 938006135807623631589225274249892318874063961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (938006135807623631589225274249892318874063961 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 938006135807623631589225274249892318874063961 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (895406358791959742149051400927755968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (938006135807623631589225274249892318874063961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082F03LogArgument / pow2z (5 : Int)) = N3.frac (938006135807623631589225274249892318874063961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (895406358791959742149051400927755968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895406358791959742149051400927755968799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (938006135807623631589225274249892318874063961 : Int) * 3 ≤ (4 : Int) * 895406358791959742149051400927755968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 767607027744968073828529780961346918577808117 rfl
  have hBridge42 : (q11EdgeS003G038082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (895406358791959742149051400927755968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895406358791959742149051400927755968799999999 rfl
  have hInt45 : (2 : Int) * 895406358791959742149051400927755968800000000 ≤ (938006135807623631589225274249892318874063961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023205689838951410469573020894165019022191883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G038082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 938006135807623631589225274249892318874063961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G038082F03LogDown_exact : rdn (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK) = q11EdgeS003G038082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogArgument = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895406358791959742149051400927755968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (938006135807623631589225274249892318874063961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK) = N3.frac (938006135807623631589225274249892318874063961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (895406358791959742149051400927755968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1151821899765 : Int) * 895406358791959742149051400927755968800000000 ≤ (938006135807623631589225274249892318874063961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 299698949513686664016557416407245975448180736 rfl
  have hInt18 : (938006135807623631589225274249892318874063961 : Int) * 1099511627776 < ((1151821899765 : Int)+1) * 895406358791959742149051400927755968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 595707409278273078132493984520509993351819263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK)) = N3.frac (1151821899765) 1099511627776 := root129_rdn_cert (1151821899765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F03LogDown = N3.frac (1151821899765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151821899765 : Int) * 1099511627776 = (1151821899765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK)) = q11EdgeS003G038082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F03LogUp_exact : rup (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK) = q11EdgeS003G038082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G038082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogArgument = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (895406358791959742149051400927755968800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (938006135807623631589225274249892318874063961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (938006135807623631589225274249892318874063961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK) = N3.frac (938006135807623631589225274249892318874063961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (895406358791959742149051400927755968800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1151821899766 : Int)-1) * 895406358791959742149051400927755968800000000 < (938006135807623631589225274249892318874063961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299698949513686664016557416407245975448180735 rfl
  have hInt18 : (938006135807623631589225274249892318874063961 : Int) * 1099511627776 ≤ (1151821899766 : Int) * 895406358791959742149051400927755968800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595707409278273078132493984520509993351819264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK)) = N3.frac (1151821899766) 1099511627776 := root129_rup_cert (1151821899766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F03LogUp = N3.frac (575910949883) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1151821899766 : Int) * 549755813888 = (575910949883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082F03LogArgument / pow2z q11EdgeS003G038082F03LogK)) = q11EdgeS003G038082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F03LogY_exact : logCoordinate q11EdgeS003G038082F03LogDown = q11EdgeS003G038082F03LogY := by
  have hBridge1 : q11EdgeS003G038082F03LogDown = N3.frac (1151821899765) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1151821899765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (52310271989 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082F03LogDown - (1 : Rat)) = N3.frac (52310271989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1151821899765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2251333527541 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082F03LogDown + (1 : Rat)) = N3.frac (2251333527541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52310271989 : Int) * 1099511627776 * (2251333527541 : Int) = (52310271989 : Int) * 1099511627776 * (2251333527541 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082F03LogDown - (1 : Rat)) / (q11EdgeS003G038082F03LogDown + (1 : Rat))) = N3.frac (52310271989) (2251333527541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082F03LogDown = ((q11EdgeS003G038082F03LogDown - (1 : Rat)) / (q11EdgeS003G038082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082F03LogDown = N3.frac (52310271989) (2251333527541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt23 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52310271989 : Int) * 2251333527541 = (52310271989 : Int) * 2251333527541 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082F03LogDown = q11EdgeS003G038082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082F03LogH0 : Rat := ((1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764 : Rat) / 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495)
def q11EdgeS003G038082F03LogH1 : Rat := ((108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589 : Rat) / 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895)
def q11EdgeS003G038082F03LogH2 : Rat := ((12895605598412927151103032164005758503931165513374428897963284740087219357344 : Rat) / 64453162739211676841406186073570136383762811703178771401777208821663669524295)
def q11EdgeS003G038082F03LogH3 : Rat := ((363478657146127462865872261951187902141204550219657 : Rat) / 2543282194430795215569814976257790771149008827940339)
def q11EdgeS003G038082F03LogH4 : Rat := ((55778156455532297082718580 : Rat) / 501781762570790057945161419)
def q11EdgeS003G038082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F03LogP1 : Rat := ((2736364555563158016121 : Rat) / 5068502652230202605506681)
def q11EdgeS003G038082F03LogP2 : Rat := ((7487690980942359293672392933431340495886641 : Rat) / 25689719135664598137068838144018088597464735635761)
def q11EdgeS003G038082F03LogP3 : Rat := ((20489052203260605667434575283951726291978301061238924106466539561 : Rat) / 130208409574165003720012497118323507845985478188239942225812543074068019241)
def q11EdgeS003G038082F03LogP4 : Rat := ((56065516226085550767187936323709908668903478280816771933297466578407839361440722262881 : Rat) / 659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121)
def q11EdgeS003G038082F03LogP5 : Rat := ((153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601 : Rat) / 3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401)
def q11EdgeS003G038082F03LogP6 : Rat := ((419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721 : Rat) / 16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081)
theorem q11EdgeS003G038082F03LogH6_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 6 0 = q11EdgeS003G038082F03LogH6 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082F03LogH5_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 5 1 = q11EdgeS003G038082F03LogH5 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5068502652230202605506681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH6)) = q11EdgeS003G038082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 5 0 q11EdgeS003G038082F03LogH6 q11EdgeS003G038082F03LogH5 q11EdgeS003G038082F03LogH6_exact hBridge32
theorem q11EdgeS003G038082F03LogH4_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 4 2 = q11EdgeS003G038082F03LogH4 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH4 = N3.frac (55778156455532297082718580) (501781762570790057945161419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55753529174532228660573491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (1 : Int) * (55753529174532228660573491 : Int) = (2736364555563158016121 : Int) * 5068502652230202605506681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH5) = N3.frac (2736364555563158016121) (55753529174532228660573491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55753529174532228660573491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (501781762570790057945161419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55753529174532228660573491 + (2736364555563158016121 : Int) * 9) * (501781762570790057945161419 : Int) = (55778156455532297082718580 : Int) * 9 * 55753529174532228660573491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH5)) = N3.frac (55778156455532297082718580) (501781762570790057945161419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (501781762570790057945161419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (501781762570790057945161419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55778156455532297082718580 : Int) * 501781762570790057945161419 = (55778156455532297082718580 : Int) * 501781762570790057945161419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH5)) = q11EdgeS003G038082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 4 1 q11EdgeS003G038082F03LogH5 q11EdgeS003G038082F03LogH4 q11EdgeS003G038082F03LogH5_exact hBridge32
theorem q11EdgeS003G038082F03LogH3_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 3 3 = q11EdgeS003G038082F03LogH3 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH3 = N3.frac (363478657146127462865872261951187902141204550219657) (2543282194430795215569814976257790771149008827940339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH4 = N3.frac (55778156455532297082718580) (501781762570790057945161419) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (501781762570790057945161419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (55778156455532297082718580 : Int) * (2543282194430795215569814976257790771149008827940339 : Int) = (152629370299574927327265342932077691346146228180 : Int) * 5068502652230202605506681 * 501781762570790057945161419 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH4) = N3.frac (152629370299574927327265342932077691346146228180) (2543282194430795215569814976257790771149008827940339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2543282194430795215569814976257790771149008827940339 + (152629370299574927327265342932077691346146228180 : Int) * 7) * (2543282194430795215569814976257790771149008827940339 : Int) = (363478657146127462865872261951187902141204550219657 : Int) * 7 * 2543282194430795215569814976257790771149008827940339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH4)) = N3.frac (363478657146127462865872261951187902141204550219657) (2543282194430795215569814976257790771149008827940339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (363478657146127462865872261951187902141204550219657 : Int) * 2543282194430795215569814976257790771149008827940339 = (363478657146127462865872261951187902141204550219657 : Int) * 2543282194430795215569814976257790771149008827940339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH4)) = q11EdgeS003G038082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 3 2 q11EdgeS003G038082F03LogH4 q11EdgeS003G038082F03LogH3 q11EdgeS003G038082F03LogH4_exact hBridge32
theorem q11EdgeS003G038082F03LogH2_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 2 4 = q11EdgeS003G038082F03LogH2 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH2 = N3.frac (12895605598412927151103032164005758503931165513374428897963284740087219357344) (64453162739211676841406186073570136383762811703178771401777208821663669524295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH3 = N3.frac (363478657146127462865872261951187902141204550219657) (2543282194430795215569814976257790771149008827940339) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2543282194430795215569814976257790771149008827940339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12890632547842335368281237214714027276752562340635754280355441764332733904859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (363478657146127462865872261951187902141204550219657 : Int) * (12890632547842335368281237214714027276752562340635754280355441764332733904859 : Int) = (994610114118356564358989858346245435720634547734923521568595150897090497 : Int) * 5068502652230202605506681 * 2543282194430795215569814976257790771149008827940339 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH3) = N3.frac (994610114118356564358989858346245435720634547734923521568595150897090497) (12890632547842335368281237214714027276752562340635754280355441764332733904859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12890632547842335368281237214714027276752562340635754280355441764332733904859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64453162739211676841406186073570136383762811703178771401777208821663669524295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12890632547842335368281237214714027276752562340635754280355441764332733904859 + (994610114118356564358989858346245435720634547734923521568595150897090497 : Int) * 5) * (64453162739211676841406186073570136383762811703178771401777208821663669524295 : Int) = (12895605598412927151103032164005758503931165513374428897963284740087219357344 : Int) * 5 * 12890632547842335368281237214714027276752562340635754280355441764332733904859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH3)) = N3.frac (12895605598412927151103032164005758503931165513374428897963284740087219357344) (64453162739211676841406186073570136383762811703178771401777208821663669524295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64453162739211676841406186073570136383762811703178771401777208821663669524295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64453162739211676841406186073570136383762811703178771401777208821663669524295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12895605598412927151103032164005758503931165513374428897963284740087219357344 : Int) * 64453162739211676841406186073570136383762811703178771401777208821663669524295 = (12895605598412927151103032164005758503931165513374428897963284740087219357344 : Int) * 64453162739211676841406186073570136383762811703178771401777208821663669524295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH3)) = q11EdgeS003G038082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 2 3 q11EdgeS003G038082F03LogH3 q11EdgeS003G038082F03LogH2 q11EdgeS003G038082F03LogH3_exact hBridge32
theorem q11EdgeS003G038082F03LogH1_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 1 5 = q11EdgeS003G038082F03LogH1 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH1 = N3.frac (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589) (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH2 = N3.frac (12895605598412927151103032164005758503931165513374428897963284740087219357344) (64453162739211676841406186073570136383762811703178771401777208821663669524295) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64453162739211676841406186073570136383762811703178771401777208821663669524295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (12895605598412927151103032164005758503931165513374428897963284740087219357344 : Int) * (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) = (35287078082018961775556551447185984376396205934129865829809679924575430429670152115709195611742624 : Int) * 5068502652230202605506681 * 64453162739211676841406186073570136383762811703178771401777208821663669524295 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH2) = N3.frac (35287078082018961775556551447185984376396205934129865829809679924575430429670152115709195611742624) (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 + (35287078082018961775556551447185984376396205934129865829809679924575430429670152115709195611742624 : Int) * 3) * (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) = (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589 : Int) * 3 * 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH2)) = N3.frac (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589) (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589 : Int) * 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 = (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589 : Int) * 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH2)) = q11EdgeS003G038082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 1 4 q11EdgeS003G038082F03LogH2 q11EdgeS003G038082F03LogH1 q11EdgeS003G038082F03LogH2_exact hBridge32
theorem q11EdgeS003G038082F03LogH0_exact : hsum (q11EdgeS003G038082F03LogY ^ 2) 0 6 = q11EdgeS003G038082F03LogH0 := by
  have hBridge1 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt2 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge6 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge8 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F03LogH0 = N3.frac (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764) (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F03LogH1 = N3.frac (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589) (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895) := rfl
  have hInt19 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2736364555563158016121 : Int) * (108928962507521770447024521260871216284387928095343566168918844873166922833409877162669439037849847589 : Int) * (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) = (298069352079850711965939154979255801381049945976775009542861950644067067289986593784174024765480852043763279092703454982269 : Int) * 5068502652230202605506681 * 326681026288319254455746894128272090900034595668228308909267105579727042208940621031661189526714314895 := rfl
  have hBridge23 : ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH1) = N3.frac (298069352079850711965939154979255801381049945976775009542861950644067067289986593784174024765480852043763279092703454982269) (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 + (298069352079850711965939154979255801381049945976775009542861950644067067289986593784174024765480852043763279092703454982269 : Int) * 1) * (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) = (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764 : Int) * 1 * 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH1)) = N3.frac (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764) (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764 : Int) * 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 = (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764 : Int) * 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F03LogY ^ 2) * q11EdgeS003G038082F03LogH1)) = q11EdgeS003G038082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 0 5 q11EdgeS003G038082F03LogH1 q11EdgeS003G038082F03LogH0 q11EdgeS003G038082F03LogH1_exact hBridge32
theorem q11EdgeS003G038082F03LogP0_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F03LogP0 := by
  have hBridge1 : q11EdgeS003G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082F03LogP1_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F03LogP1 := by
  have hBridge1 : q11EdgeS003G038082F03LogP1 = N3.frac (2736364555563158016121) (5068502652230202605506681) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2736364555563158016121 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 1 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP0 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2736364555563158016121 : Int) * 5068502652230202605506681 = (2736364555563158016121 : Int) * 5068502652230202605506681 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP0 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 0 q11EdgeS003G038082F03LogP0 q11EdgeS003G038082F03LogP1 q11EdgeS003G038082F03LogP0_exact hBridge19
theorem q11EdgeS003G038082F03LogP2_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F03LogP2 := by
  have hBridge1 : q11EdgeS003G038082F03LogP2 = N3.frac (7487690980942359293672392933431340495886641) (25689719135664598137068838144018088597464735635761) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP1 = N3.frac (2736364555563158016121) (5068502652230202605506681) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25689719135664598137068838144018088597464735635761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2736364555563158016121 : Int) * (2736364555563158016121 : Int) * (25689719135664598137068838144018088597464735635761 : Int) = (7487690980942359293672392933431340495886641 : Int) * 5068502652230202605506681 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP1 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (7487690980942359293672392933431340495886641) (25689719135664598137068838144018088597464735635761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25689719135664598137068838144018088597464735635761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25689719135664598137068838144018088597464735635761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7487690980942359293672392933431340495886641 : Int) * 25689719135664598137068838144018088597464735635761 = (7487690980942359293672392933431340495886641 : Int) * 25689719135664598137068838144018088597464735635761 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP1 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 1 q11EdgeS003G038082F03LogP1 q11EdgeS003G038082F03LogP2 q11EdgeS003G038082F03LogP1_exact hBridge19
theorem q11EdgeS003G038082F03LogP3_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F03LogP3 := by
  have hBridge1 : q11EdgeS003G038082F03LogP3 = N3.frac (20489052203260605667434575283951726291978301061238924106466539561) (130208409574165003720012497118323507845985478188239942225812543074068019241) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP2 = N3.frac (7487690980942359293672392933431340495886641) (25689719135664598137068838144018088597464735635761) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (25689719135664598137068838144018088597464735635761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (130208409574165003720012497118323507845985478188239942225812543074068019241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7487690980942359293672392933431340495886641 : Int) * (2736364555563158016121 : Int) * (130208409574165003720012497118323507845985478188239942225812543074068019241 : Int) = (20489052203260605667434575283951726291978301061238924106466539561 : Int) * 25689719135664598137068838144018088597464735635761 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP2 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (20489052203260605667434575283951726291978301061238924106466539561) (130208409574165003720012497118323507845985478188239942225812543074068019241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (130208409574165003720012497118323507845985478188239942225812543074068019241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (130208409574165003720012497118323507845985478188239942225812543074068019241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20489052203260605667434575283951726291978301061238924106466539561 : Int) * 130208409574165003720012497118323507845985478188239942225812543074068019241 = (20489052203260605667434575283951726291978301061238924106466539561 : Int) * 130208409574165003720012497118323507845985478188239942225812543074068019241 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP2 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 2 q11EdgeS003G038082F03LogP2 q11EdgeS003G038082F03LogP3 q11EdgeS003G038082F03LogP2_exact hBridge19
theorem q11EdgeS003G038082F03LogP4_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F03LogP4 := by
  have hBridge1 : q11EdgeS003G038082F03LogP4 = N3.frac (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881) (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP3 = N3.frac (20489052203260605667434575283951726291978301061238924106466539561) (130208409574165003720012497118323507845985478188239942225812543074068019241) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (130208409574165003720012497118323507845985478188239942225812543074068019241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20489052203260605667434575283951726291978301061238924106466539561 : Int) * (2736364555563158016121 : Int) * (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 : Int) = (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881 : Int) * 130208409574165003720012497118323507845985478188239942225812543074068019241 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP3 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881) (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881 : Int) * 659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 = (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881 : Int) * 659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP3 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 3 q11EdgeS003G038082F03LogP3 q11EdgeS003G038082F03LogP4 q11EdgeS003G038082F03LogP3_exact hBridge19
theorem q11EdgeS003G038082F03LogP5_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F03LogP5 := by
  have hBridge1 : q11EdgeS003G038082F03LogP5 = N3.frac (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601) (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP4 = N3.frac (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881) (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56065516226085550767187936323709908668903478280816771933297466578407839361440722262881 : Int) * (2736364555563158016121 : Int) * (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 : Int) = (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601 : Int) * 659961669269331827183327058844994123030372920541875371533872940565105135775637618245780180862049121 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP4 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601) (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601 : Int) * 3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 = (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601 : Int) * 3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP4 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 4 q11EdgeS003G038082F03LogP4 q11EdgeS003G038082F03LogP5 q11EdgeS003G038082F03LogP4_exact hBridge19
theorem q11EdgeS003G038082F03LogP6_exact : (q11EdgeS003G038082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F03LogP6 := by
  have hBridge1 : q11EdgeS003G038082F03LogP6 = N3.frac (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721) (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081) := rfl
  have hBridge2 : q11EdgeS003G038082F03LogP5 = N3.frac (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601) (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401) := rfl
  have hBridge3 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hInt4 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge8 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge10 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge9.trans hBridge8
  have hInt11 : (3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153415691390411612407668199659469987945899254904529133840855196829911454982831686843369973196860421797904601 : Int) * (2736364555563158016121 : Int) * (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 : Int) = (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721 : Int) * 3345017471061880164147037559713278790546040700149403405354270410950792111118890994822598945064445587884973893111524115677401 * 5068502652230202605506681 := rfl
  have hBridge15 : (q11EdgeS003G038082F03LogP5 * (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721) (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721 : Int) * 16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 = (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721 : Int) * 16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 := rfl
  have hBridge19 : (q11EdgeS003G038082F03LogP5 * (q11EdgeS003G038082F03LogY ^ 2)) = q11EdgeS003G038082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03LogY ^ 2) 5 q11EdgeS003G038082F03LogP5 q11EdgeS003G038082F03LogP6 q11EdgeS003G038082F03LogP5_exact hBridge19
def q11EdgeS003G038082F03LogPositive : QI := ⟨((1930860476101 : Rat) / 549755813888), ((965430238051 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082F03LogPositive_exact : logPos q11EdgeS003G038082F03LogArgument q11EdgeS003G038082F03LogK = q11EdgeS003G038082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082F03LogArgument q11EdgeS003G038082F03LogK q11EdgeS003G038082F03LogDown q11EdgeS003G038082F03LogUp q11EdgeS003G038082F03LogY q11EdgeS003G038082F03LogH0 q11EdgeS003G038082F03LogP6 q11EdgeS003G038082F03LogPositive
    q11EdgeS003G038082F03LogDown_exact q11EdgeS003G038082F03LogUp_exact q11EdgeS003G038082F03LogY_exact q11EdgeS003G038082F03LogH0_exact q11EdgeS003G038082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03LogDown = N3.frac (1151821899765) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082F03LogUp = N3.frac (575910949883) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082F03LogY = N3.frac (52310271989) (2251333527541) := rfl
  have hBridge7 : q11EdgeS003G038082F03LogH0 = N3.frac (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764) (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495) := rfl
  have hBridge8 : q11EdgeS003G038082F03LogP6 = N3.frac (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721) (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1151821899765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151821899764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2251333527541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2251333527540 rfl
  have hInt15 : (0 : Int) * 2251333527541 ≤ (52310271989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52310271989 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G038082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52310271989 : Int) * (1656081717527710531964749531213052257121671196519931460659906715371286162071141029030970651831666046855105840369297140715295764 : Int) * (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) = (86630085079884806571535926538015008676904982556184684966757773708439586258693322796187419901991071954007004583100349635577127427419554596 : Int) * 2251333527541 * 1655783648175630681252783592058073001320290146573954685650363853420642095003851042437186477806900566003062077090204437260313495 := rfl
  have hBridge21 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0) = N3.frac (86630085079884806571535926538015008676904982556184684966757773708439586258693322796187419901991071954007004583100349635577127427419554596) (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (86630085079884806571535926538015008676904982556184684966757773708439586258693322796187419901991071954007004583100349635577127427419554596 : Int) * (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) = (173260170159769613143071853076030017353809965112369369933515547416879172517386645592374839803982143908014009166200699271154254854839109192 : Int) * 1 * 3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) = N3.frac (173260170159769613143071853076030017353809965112369369933515547416879172517386645592374839803982143908014009166200699271154254854839109192) (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (38169626261165263672815691989453497559554289786873796821409237040683071191353212138946792145458960118160170643937817349362426784921068436877963635714605950586821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52310271989 : Int) * (419801260187938279457997255473939956709282824903615839076333877764380566788264664669281524284757066457700382773268774093978072721 : Int) * (38169626261165263672815691989453497559554289786873796821409237040683071191353212138946792145458960118160170643937817349362426784921068436877963635714605950586821 : Int) = (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 2251333527541 * 16954229923833504605389268916589942062226984785275219708739025578530043520010377651441237491964579371276485771482600297539272609052351200285146216081 := rfl
  have hBridge31 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) = N3.frac (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069) (38169626261165263672815691989453497559554289786873796821409237040683071191353212138946792145458960118160170643937817349362426784921068436877963635714605950586821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2251333527541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (52310271989 : Int) * (52310271989 : Int) * (5068502652230202605506681 : Int) = (2736364555563158016121 : Int) * 2251333527541 * 2251333527541 := rfl
  have hBridge36 : (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) = N3.frac (2736364555563158016121) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G038082F03LogY ^ 2) = (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogY) := pow_two q11EdgeS003G038082F03LogY
  have hBridge38 : (q11EdgeS003G038082F03LogY ^ 2) = N3.frac (2736364555563158016121) (5068502652230202605506681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5068502652230202605506681 - (2736364555563158016121 : Int) * 1) * (5068502652230202605506681 : Int) = (5065766287674639447490560 : Int) * 1 * 5068502652230202605506681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2)) = N3.frac (5065766287674639447490560) (5068502652230202605506681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (38169626261165263672815691989453497559554289786873796821409237040683071191353212138946792145458960118160170643937817349362426784921068436877963635714605950586821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5068502652230202605506681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38149019383835489006524332782788168857339903024254774962531724170245660703539932924928891221622106417249736289279431746862723446351284706704687404083770776616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5065766287674639447490560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 5068502652230202605506681 * (38149019383835489006524332782788168857339903024254774962531724170245660703539932924928891221622106417249736289279431746862723446351284706704687404083770776616960 : Int) = (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 38169626261165263672815691989453497559554289786873796821409237040683071191353212138946792145458960118160170643937817349362426784921068436877963635714605950586821 * (5065766287674639447490560 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))) = N3.frac (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069) (38149019383835489006524332782788168857339903024254774962531724170245660703539932924928891221622106417249736289279431746862723446351284706704687404083770776616960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (38149019383835489006524332782788168857339903024254774962531724170245660703539932924928891221622106417249736289279431746862723446351284706704687404083770776616960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * (19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 : Int) = (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 1 * 38149019383835489006524332782788168857339903024254774962531724170245660703539932924928891221622106417249736289279431746862723446351284706704687404083770776616960 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2)))) = N3.frac (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069) (19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G038082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G038082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G038082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G038082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((575910949883 : Int) * 1099511627776 - (1151821899765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1151821899765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1151821899765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1151821899765 : Int) = (1 : Int) * 1099511627776 * (1151821899765 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) / q11EdgeS003G038082F03LogDown) = N3.frac (1) (1151821899765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((173260170159769613143071853076030017353809965112369369933515547416879172517386645592374839803982143908014009166200699271154254854839109192 : Int) * 19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 - (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795) * (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) = (9752172544357027282157472939358379660065137085812580215174104192220773972241225067306662784956003015874677609113380927182583153062783933786961545934735713669769 : Int) * 3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 * 19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) = N3.frac (9752172544357027282157472939358379660065137085812580215174104192220773972241225067306662784956003015874677609113380927182583153062783933786961545934735713669769) (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G038082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((9752172544357027282157472939358379660065137085812580215174104192220773972241225067306662784956003015874677609113380927182583153062783933786961545934735713669769 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280) * (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Int) = (14055853200678720220603732591774354239603069698100460923006347126104734661378906275618568726073731054727801811116997337861136580893846330010140195703569487142294211950805025701 : Int) * 209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogK : Rat) * L2.lo)) = N3.frac (14055853200678720220603732591774354239603069698100460923006347126104734661378906275618568726073731054727801811116997337861136580893846330010140195703569487142294211950805025701) (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((173260170159769613143071853076030017353809965112369369933515547416879172517386645592374839803982143908014009166200699271154254854839109192 : Int) * 19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 + (21959918101756008655592527935057318236917469971834407251651479678829826704800104782167995268548150833192055786339099691456590031037531312069 : Int) * 3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795) * (23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920 : Int) = (1083574727150780809182287904177445761165352522264871246265143170177903436864173068915657663606845035675819278335715582834756486706916014111000725179729044726143 : Int) * 3727721241491948690737258261433586602189301966063965338079919427891652027050256419349821122996234560691503245023092436594112398381876465795 * 19074509691917744503262166391394084428669951512127387481265862085122830351769966462464445610811053208624868144639715873431361723175642353352343702041885388308480 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) = N3.frac (1083574727150780809182287904177445761165352522264871246265143170177903436864173068915657663606845035675819278335715582834756486706916014111000725179729044726143) (23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1151821899765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1083574727150780809182287904177445761165352522264871246265143170177903436864173068915657663606845035675819278335715582834756486706916014111000725179729044726143 : Int) * 1151821899765 + (1 : Int) * 23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920) * (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) = (9752172544539190520424057097408158288024179214530108966164074648961552903712672152508643302212605991594374312494534600939818448614195531112906988011499466354039 : Int) * 23313289623455021059542647811703880968374385181489029143769386992927903763274403454123211302102398366097061065670763845304997661659118431875086746940082141265920 * 1151821899765 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) / q11EdgeS003G038082F03LogDown)) = N3.frac (9752172544539190520424057097408158288024179214530108966164074648961552903712672152508643302212605991594374312494534600939818448614195531112906988011499466354039) (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G038082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((9752172544539190520424057097408158288024179214530108966164074648961552903712672152508643302212605991594374312494534600939818448614195531112906988011499466354039 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280) * (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Int) = (14055853200682194708658307218527307856234357488022110920613899040127328831814641396389666599505965840401996933110553581762038433377721527809148953044027862732020639097951321179 : Int) * 209819606611095189535883830305334928715369466633401262293924482936351133869469631087108901718921585294873549591036874607744978954932065886875780722460739271393280 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) / q11EdgeS003G038082F03LogDown)) + ((q11EdgeS003G038082F03LogK : Rat) * L2.hi)) = N3.frac (14055853200682194708658307218527307856234357488022110920613899040127328831814641396389666599505965840401996933110553581762038433377721527809148953044027862732020639097951321179) (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3861720952202 : Int) * 4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 ≤ (14055853200678720220603732591774354239603069698100460923006347126104734661378906275618568726073731054727801811116997337861136580893846330010140195703569487142294211950805025701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2407603086443184717440442846230924235542144186351132028952500042186255390868265603594784607401581543100148239355506132257319222261773231602160863540250505932786242108025470976 rfl
  have hInt114 : (14055853200678720220603732591774354239603069698100460923006347126104734661378906275618568726073731054727801811116997337861136580893846330010140195703569487142294211950805025701 : Int) * 1099511627776 < ((3861720952202 : Int)+1) * 4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1594388311626105244105192955186139071559476805039120318877785658351447815565405033290074510467253625640573455419824880616234606071739377629326042939789839667213757891974529023 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogK : Rat) * L2.lo))) = N3.frac (3861720952202) 1099511627776 := root129_rdn_cert (3861720952202 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3861720952204 : Int)-1) * 4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 < (14055853200682194708658307218527307856234357488022110920613899040127328831814641396389666599505965840401996933110553581762038433377721527809148953044027862732020639097951321179 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2225851704947510140302475482907364436307439568186790298529130719692050022636366078798418715577510556133350459069242978343212918350351885057051123693098015416285456332073467903 rfl
  have hInt118 : (14055853200682194708658307218527307856234357488022110920613899040127328831814641396389666599505965840401996933110553581762038433377721527809148953044027862732020639097951321179 : Int) * 1099511627776 ≤ (3861720952204 : Int) * 4001991398069289961545635801417063307101620991390252347830285700537703206433670636884859117868835168740721694775331012873553828333512609231486906480040345600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1776139693121779821243160318509698870794181423203462049301154980845653183797304558086440402291324612607371235706088034530340909983160724174435782786942330183714543667926532096 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) / q11EdgeS003G038082F03LogDown)) + ((q11EdgeS003G038082F03LogK : Rat) * L2.hi))) = N3.frac (3861720952204) 1099511627776 := root129_rup_cert (3861720952204 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G038082F03LogPositive.lo = N3.frac (1930860476101) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G038082F03LogPositive.hi = N3.frac (965430238051) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3861720952202 : Int) * 549755813888 = (1930860476101 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogK : Rat) * L2.lo))) = q11EdgeS003G038082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3861720952204 : Int) * 274877906944 = (965430238051 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082F03LogY * q11EdgeS003G038082F03LogP6) / ((1 : Rat) - (q11EdgeS003G038082F03LogY ^ 2))))) + ((q11EdgeS003G038082F03LogUp - q11EdgeS003G038082F03LogDown) / q11EdgeS003G038082F03LogDown)) + ((q11EdgeS003G038082F03LogK : Rat) * L2.hi))) = q11EdgeS003G038082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G038082F03LogValue : QI := ⟨((1930860476101 : Rat) / 549755813888), ((965430238051 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082F03LogValue_exact : logI q11EdgeS003G038082F03LogArgument = q11EdgeS003G038082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082F03LogArgument q11EdgeS003G038082F03LogK q11EdgeS003G038082F03LogPositive q11EdgeS003G038082F03LogValue q11EdgeS003G038082F03LogK_exact q11EdgeS003G038082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03LogArgument = N3.frac (938006135807623631589225274249892318874063961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (938006135807623631589225274249892318874063961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 938006135807623631589225274249892318874063960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F03LogPositive.lo = N3.frac (1930860476101) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G038082F03LogPositive.hi = N3.frac (965430238051) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G038082F03LogValue.lo = N3.frac (1930860476101) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G038082F03LogValue.hi = N3.frac (965430238051) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1930860476101 : Int) * 549755813888 = (1930860476101 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G038082F03LogPositive.lo = q11EdgeS003G038082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (965430238051 : Int) * 274877906944 = (965430238051 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G038082F03LogPositive.hi = q11EdgeS003G038082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082F03AtanMagnitude : Rat := ((30502602539312077967781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082F03AtanReduced : Rat := ((2756333458850000000000 : Rat) / 30502602539312077967781)
def q11EdgeS003G038082F03AtanRatio : Rat := ((2756333458850000000000 : Rat) / 30502602539312077967781)
def q11EdgeS003G038082F03AtanDown : Rat := ((99356134747 : Rat) / 1099511627776)
def q11EdgeS003G038082F03AtanUp : Rat := ((24839033687 : Rat) / 274877906944)
def q11EdgeS003G038082F03AtanIndex : Nat := 0
theorem q11EdgeS003G038082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082F03AtanArgument = q11EdgeS003G038082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082F03AtanArgument = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (30502602539312077967781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30502602539312077967781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082F03AtanMagnitude = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30502602539312077967781 : Int) * 2756333458850000000000 = (30502602539312077967781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082F03AtanArgument = q11EdgeS003G038082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082F03AtanMagnitude = q11EdgeS003G038082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G038082F03AtanMagnitude = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (30502602539312077967781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27746269080462077967780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (30502602539312077967781 : Int) = (2756333458850000000000 : Int) * 1 * (30502602539312077967781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082F03AtanMagnitude) = N3.frac (2756333458850000000000) (30502602539312077967781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082F03AtanReduced = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hInt14 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 30502602539312077967781 = (2756333458850000000000 : Int) * 30502602539312077967781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082F03AtanMagnitude) = q11EdgeS003G038082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082F03AtanIndex_exact : atIdx q11EdgeS003G038082F03AtanReduced = q11EdgeS003G038082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G038082F03AtanReduced = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (30502602539312077967781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30502602539312077967780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2756333458850000000000 : Int) * 8 < (1 : Int) * 30502602539312077967781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8451934868512077967780 rfl
  have hBridge13 : q11EdgeS003G038082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G038082F03AtanIndex]
theorem q11EdgeS003G038082F03AtanRatio_exact : (q11EdgeS003G038082F03AtanReduced - (q11EdgeS003G038082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082F03AtanReduced * ((q11EdgeS003G038082F03AtanIndex : Rat) / 4)) = q11EdgeS003G038082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G038082F03AtanReduced = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G038082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G038082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G038082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 1 - (0 : Int) * 30502602539312077967781) * (30502602539312077967781 : Int) = (2756333458850000000000 : Int) * 30502602539312077967781 * 1 := rfl
  have hBridge16 : (q11EdgeS003G038082F03AtanReduced - ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2756333458850000000000) (30502602539312077967781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 30502602539312077967781 * 1 := rfl
  have hBridge22 : (q11EdgeS003G038082F03AtanReduced * ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082F03AtanReduced * ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2756333458850000000000 : Int) * 1 * (30502602539312077967781 : Int) = (2756333458850000000000 : Int) * 30502602539312077967781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F03AtanReduced - ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F03AtanReduced * ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2756333458850000000000) (30502602539312077967781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082F03AtanRatio = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hInt35 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (30502602539312077967781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2756333458850000000000 : Int) * 30502602539312077967781 = (2756333458850000000000 : Int) * 30502602539312077967781 := rfl
  have hBridge38 : ((q11EdgeS003G038082F03AtanReduced - ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F03AtanReduced * ((q11EdgeS003G038082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082F03AtanDown_exact : rdn q11EdgeS003G038082F03AtanRatio = q11EdgeS003G038082F03AtanDown := by
  have hBridge1 : q11EdgeS003G038082F03AtanRatio = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hInt2 : 0 < (30502602539312077967781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (99356134747 : Int) * 30502602539312077967781 ≤ (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3540629766181039413593 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 < ((99356134747 : Int)+1) * 30502602539312077967781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26961972773131038554187 rfl
  have hBridge5 : (rdn q11EdgeS003G038082F03AtanRatio) = N3.frac (99356134747) 1099511627776 := root129_rdn_cert (99356134747 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99356134747 : Int) * 1099511627776 = (99356134747 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082F03AtanRatio) = q11EdgeS003G038082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082F03AtanUp_exact : rup q11EdgeS003G038082F03AtanRatio = q11EdgeS003G038082F03AtanUp := by
  have hBridge1 : q11EdgeS003G038082F03AtanRatio = N3.frac (2756333458850000000000) (30502602539312077967781) := rfl
  have hInt2 : 0 < (30502602539312077967781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((99356134748 : Int)-1) * 30502602539312077967781 < (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3540629766181039413592 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 ≤ (99356134748 : Int) * 30502602539312077967781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26961972773131038554188 rfl
  have hBridge5 : (rup q11EdgeS003G038082F03AtanRatio) = N3.frac (99356134748) 1099511627776 := root129_rup_cert (99356134748 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F03AtanUp = N3.frac (24839033687) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (99356134748 : Int) * 274877906944 = (24839033687 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082F03AtanRatio) = q11EdgeS003G038082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082F03AtanH0 : Rat := ((8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G038082F03AtanH1 : Rat := ((2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G038082F03AtanH2 : Rat := ((1217328496309246995296918108499154922537035166066822222325324390237709725613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082F03AtanH3 : Rat := ((143775877064509385945815188745964273832085087207759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082F03AtanH4 : Rat := ((13209339242154144734981855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F03AtanP1 : Rat := ((9871641511864020754009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082F03AtanP2 : Rat := ((97449306138756969405028059998556280889572081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082F03AtanP3 : Rat := ((961984615781698648086894638284882871015030851091885257690975222729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082F03AtanP4 : Rat := ((9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082F03AtanP5 : Rat := ((93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082F03AtanP6 : Rat := ((925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082F03AtanH6_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 6 0 = q11EdgeS003G038082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082F03AtanH5_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 5 1 = q11EdgeS003G038082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9871641511864020754009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH6)) = q11EdgeS003G038082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 5 0 q11EdgeS003G038082F03AtanH6 q11EdgeS003G038082F03AtanH5 q11EdgeS003G038082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_24acfc4e33513aec : q11EdgeS003G038082F03AtanH4 = N3.frac (13209339242154144734981855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanH4_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 4 2 = q11EdgeS003G038082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH4 = N3.frac (13209339242154144734981855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24acfc4e33513aec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9871641511864020754009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9871641511864020754009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH5) = N3.frac (-9871641511864020754009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9871641511864020754009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13209339242154144734981855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH5)) = N3.frac (13209339242154144734981855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13209339242154144734981855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13209339242154144734981855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH5)) = q11EdgeS003G038082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 4 1 q11EdgeS003G038082F03AtanH5 q11EdgeS003G038082F03AtanH4 q11EdgeS003G038082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a9099d3e810cf10e : q11EdgeS003G038082F03AtanH3 = N3.frac (143775877064509385945815188745964273832085087207759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanH3_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 3 3 = q11EdgeS003G038082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH3 = N3.frac (143775877064509385945815188745964273832085087207759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9099d3e810cf10e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH4 = N3.frac (13209339242154144734981855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_24acfc4e33513aec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9871641511864020754009 : Int) * (13209339242154144734981855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-130397861607143279478515670421106444836033506695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH4) = N3.frac (-130397861607143279478515670421106444836033506695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-130397861607143279478515670421106444836033506695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143775877064509385945815188745964273832085087207759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH4)) = N3.frac (143775877064509385945815188745964273832085087207759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143775877064509385945815188745964273832085087207759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143775877064509385945815188745964273832085087207759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH4)) = q11EdgeS003G038082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 3 2 q11EdgeS003G038082F03AtanH4 q11EdgeS003G038082F03AtanH3 q11EdgeS003G038082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_50f69488d86ab882 : q11EdgeS003G038082F03AtanH2 = N3.frac (1217328496309246995296918108499154922537035166066822222325324390237709725613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanH2_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 2 4 = q11EdgeS003G038082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH2 = N3.frac (1217328496309246995296918108499154922537035166066822222325324390237709725613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50f69488d86ab882
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH3 = N3.frac (143775877064509385945815188745964273832085087207759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a9099d3e810cf10e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9871641511864020754009 : Int) * (143775877064509385945815188745964273832085087207759 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1419303916434669020861411903137521786282234893596343130589741451615155831 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH3) = N3.frac (-1419303916434669020861411903137521786282234893596343130589741451615155831) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1419303916434669020861411903137521786282234893596343130589741451615155831 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217328496309246995296918108499154922537035166066822222325324390237709725613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH3)) = N3.frac (1217328496309246995296918108499154922537035166066822222325324390237709725613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217328496309246995296918108499154922537035166066822222325324390237709725613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217328496309246995296918108499154922537035166066822222325324390237709725613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH3)) = q11EdgeS003G038082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 2 3 q11EdgeS003G038082F03AtanH3 q11EdgeS003G038082F03AtanH2 q11EdgeS003G038082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_603bb4fba3c8f6d7 : q11EdgeS003G038082F03AtanH1 = N3.frac (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanH1_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 1 5 = q11EdgeS003G038082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH1 = N3.frac (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_603bb4fba3c8f6d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH2 = N3.frac (1217328496309246995296918108499154922537035166066822222325324390237709725613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_50f69488d86ab882
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9871641511864020754009 : Int) * (1217328496309246995296918108499154922537035166066822222325324390237709725613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12017030517741370017182836332743320502675951687721773961176347464623422297878414837112416759732517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH2) = N3.frac (-12017030517741370017182836332743320502675951687721773961176347464623422297878414837112416759732517) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12017030517741370017182836332743320502675951687721773961176347464623422297878414837112416759732517 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH2)) = N3.frac (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH2)) = q11EdgeS003G038082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 1 4 q11EdgeS003G038082F03AtanH2 q11EdgeS003G038082F03AtanH1 q11EdgeS003G038082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b93392509d5ffe8b : q11EdgeS003G038082F03AtanH0 = N3.frac (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanH0_exact : hsum (-q11EdgeS003G038082F03AtanDown ^ 2) 0 6 = q11EdgeS003G038082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge8 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (-9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F03AtanH0 = N3.frac (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b93392509d5ffe8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F03AtanH1 = N3.frac (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_603bb4fba3c8f6d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9871641511864020754009 : Int) * (2455047995970909775149067234293089371863447771634212175327656709570040360978761420439408793652012763 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24235353710645006105404278180931629505867077787220217550779888846416571446217180026264423691436620329922002053247751416867 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH1) = N3.frac (-24235353710645006105404278180931629505867077787220217550779888846416571446217180026264423691436620329922002053247751416867) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24235353710645006105404278180931629505867077787220217550779888846416571446217180026264423691436620329922002053247751416867 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH1)) = N3.frac (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F03AtanDown ^ 2)) * q11EdgeS003G038082F03AtanH1)) = q11EdgeS003G038082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F03AtanDown ^ 2) 0 5 q11EdgeS003G038082F03AtanH1 q11EdgeS003G038082F03AtanH0 q11EdgeS003G038082F03AtanH1_exact hBridge33
theorem q11EdgeS003G038082F03AtanP0_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c726fbc7c5d71f7e : q11EdgeS003G038082F03AtanP1 = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP1_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP1 = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c726fbc7c5d71f7e
  have hBridge2 : q11EdgeS003G038082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP0 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9871641511864020754009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9871641511864020754009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP0 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 0 q11EdgeS003G038082F03AtanP0 q11EdgeS003G038082F03AtanP1 q11EdgeS003G038082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_36e997b1734483ee : q11EdgeS003G038082F03AtanP2 = N3.frac (97449306138756969405028059998556280889572081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP2_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP2 = N3.frac (97449306138756969405028059998556280889572081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36e997b1734483ee
  have hBridge2 : q11EdgeS003G038082F03AtanP1 = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c726fbc7c5d71f7e
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9871641511864020754009 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (97449306138756969405028059998556280889572081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP1 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (97449306138756969405028059998556280889572081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97449306138756969405028059998556280889572081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (97449306138756969405028059998556280889572081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP1 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 1 q11EdgeS003G038082F03AtanP1 q11EdgeS003G038082F03AtanP2 q11EdgeS003G038082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_51d935b02baf6f00 : q11EdgeS003G038082F03AtanP3 = N3.frac (961984615781698648086894638284882871015030851091885257690975222729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP3_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP3 = N3.frac (961984615781698648086894638284882871015030851091885257690975222729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51d935b02baf6f00
  have hBridge2 : q11EdgeS003G038082F03AtanP2 = N3.frac (97449306138756969405028059998556280889572081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_36e997b1734483ee
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97449306138756969405028059998556280889572081 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (961984615781698648086894638284882871015030851091885257690975222729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP2 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (961984615781698648086894638284882871015030851091885257690975222729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (961984615781698648086894638284882871015030851091885257690975222729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (961984615781698648086894638284882871015030851091885257690975222729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP2 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 2 q11EdgeS003G038082F03AtanP2 q11EdgeS003G038082F03AtanP3 q11EdgeS003G038082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_57b1a8060bb609d9 : q11EdgeS003G038082F03AtanP4 = N3.frac (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP4_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP4 = N3.frac (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57b1a8060bb609d9
  have hBridge2 : q11EdgeS003G038082F03AtanP3 = N3.frac (961984615781698648086894638284882871015030851091885257690975222729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51d935b02baf6f00
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (961984615781698648086894638284882871015030851091885257690975222729 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP3 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP3 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 3 q11EdgeS003G038082F03AtanP3 q11EdgeS003G038082F03AtanP4 q11EdgeS003G038082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_54c5da69ab585411 : q11EdgeS003G038082F03AtanP5 = N3.frac (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP5_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP5 = N3.frac (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54c5da69ab585411
  have hBridge2 : q11EdgeS003G038082F03AtanP4 = N3.frac (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_57b1a8060bb609d9
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9496367266925176761619931273239234244007081071344969832203970720055534781775847294670561 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP4 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP4 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 4 q11EdgeS003G038082F03AtanP4 q11EdgeS003G038082F03AtanP5 q11EdgeS003G038082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73dc59a4c1736987 : q11EdgeS003G038082F03AtanP6 = N3.frac (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanP6_exact : (q11EdgeS003G038082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G038082F03AtanP6 = N3.frac (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73dc59a4c1736987
  have hBridge2 : q11EdgeS003G038082F03AtanP5 = N3.frac (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_54c5da69ab585411
  have hBridge3 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (99356134747 : Int) * (99356134747 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9871641511864020754009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F03AtanDown ^ 2) = (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanDown) := pow_two q11EdgeS003G038082F03AtanDown
  have hBridge10 : (q11EdgeS003G038082F03AtanDown ^ 2) = N3.frac (9871641511864020754009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93744733324085250657334942954435966067979927057180128073426094337299010368908922271770651888823771922475029049 : Int) * (9871641511864020754009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F03AtanP5 * (q11EdgeS003G038082F03AtanDown ^ 2)) = N3.frac (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F03AtanP5 * (q11EdgeS003G038082F03AtanDown ^ 2)) = q11EdgeS003G038082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F03AtanDown ^ 2) 5 q11EdgeS003G038082F03AtanP5 q11EdgeS003G038082F03AtanP6 q11EdgeS003G038082F03AtanP5_exact hBridge19
def q11EdgeS003G038082F03AtanSeries : QI := ⟨((13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Rat) / (45045 * 2 ^ 520)), ((13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G038082F03AtanShifted : QI := ⟨((13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Rat) / (45045 * 2 ^ 520)), ((13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G038082F03AtanPositive : QI := ⟨((4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G038082F03AtanValue : QI := ⟨((814010904653 : Rat) / 549755813888), ((407005452327 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_cf30eef5db4c2d47 : q11EdgeS003G038082F03AtanSeries.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe77de5b04322057 : q11EdgeS003G038082F03AtanSeries.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanSeries_exact : atser q11EdgeS003G038082F03AtanRatio = q11EdgeS003G038082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082F03AtanRatio q11EdgeS003G038082F03AtanDown q11EdgeS003G038082F03AtanUp q11EdgeS003G038082F03AtanH0 q11EdgeS003G038082F03AtanP6 q11EdgeS003G038082F03AtanSeries
    q11EdgeS003G038082F03AtanDown_exact q11EdgeS003G038082F03AtanUp_exact q11EdgeS003G038082F03AtanH0_exact q11EdgeS003G038082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03AtanDown = N3.frac (99356134747) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082F03AtanUp = N3.frac (24839033687) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G038082F03AtanH0 = N3.frac (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b93392509d5ffe8b
  have hBridge7 : q11EdgeS003G038082F03AtanP6 = N3.frac (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73dc59a4c1736987
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (99356134747 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 99356134747 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (99356134747 : Int) * (8923260473860493257052355652809504515046563494366039254407454781566927438842137559365456725424240965595482488832322313130973 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (886580670023462239327578756274308279719271251525523371501598490918673094412371021009824030228448266117902149254903138432375680847218831 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) = N3.frac (886580670023462239327578756274308279719271251525523371501598490918673094412371021009824030228448266117902149254903138432375680847218831) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (99356134747 : Int) * (925414401000662371662836426732973364526012861385775778421351083566015748922189796987717786929146155733999746077619571131391158207441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) = N3.frac (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat)) = N3.frac (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((886580670023462239327578756274308279719271251525523371501598490918673094412371021009824030228448266117902149254903138432375680847218831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) - ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat))) = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((886580670023462239327578756274308279719271251525523371501598490918673094412371021009824030228448266117902149254903138432375680847218831 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (91945597922636102235185370466701294593808483642500171389960573200579518019837209487820263142140880790764325460551754830334851156422902974052427 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933533421114133962978073902064849468850810987110969327546059009646276306215303186540017725077592801340923885892892087507852205421352996476581430564440681262883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) + ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat))) = N3.frac (13933533421114133962978073902064849468850810987110969327546059009646276306215303186540017725077592801340923885892892087507852205421352996476581430564440681262883) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24839033687 : Int) * 1099511627776 - (99356134747 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082F03AtanUp - q11EdgeS003G038082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13933533421114133962978073902064849468850810987110969327546059009646276306215303186540017725077592801340923885892892087507852205421352996476581430564440681262883 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) + ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F03AtanUp - q11EdgeS003G038082F03AtanDown)) = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082F03AtanSeries.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf30eef5db4c2d47
  have hBridge52 : q11EdgeS003G038082F03AtanSeries.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe77de5b04322057
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) - ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat))) = q11EdgeS003G038082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanH0) + ((q11EdgeS003G038082F03AtanDown * q11EdgeS003G038082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F03AtanUp - q11EdgeS003G038082F03AtanDown)) = q11EdgeS003G038082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_78c6bc8622f82de8 : q11EdgeS003G038082F03AtanShifted.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a8bd30149041ee79 : q11EdgeS003G038082F03AtanShifted.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanShifted_exact : atanS q11EdgeS003G038082F03AtanReduced = q11EdgeS003G038082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082F03AtanReduced q11EdgeS003G038082F03AtanRatio q11EdgeS003G038082F03AtanIndex q11EdgeS003G038082F03AtanSeries q11EdgeS003G038082F03AtanShifted
    q11EdgeS003G038082F03AtanIndex_exact q11EdgeS003G038082F03AtanRatio_exact q11EdgeS003G038082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03AtanSeries.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cf30eef5db4c2d47
  have hBridge5 : q11EdgeS003G038082F03AtanSeries.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe77de5b04322057
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G038082F03AtanSeries.lo) = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G038082F03AtanSeries.hi) = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G038082F03AtanShifted.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78c6bc8622f82de8
  have hBridge17 : q11EdgeS003G038082F03AtanShifted.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8bd30149041ee79
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G038082F03AtanSeries.lo) = q11EdgeS003G038082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G038082F03AtanSeries.hi) = q11EdgeS003G038082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G038082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a8e6f99b16794004 : q11EdgeS003G038082F03AtanPositive.lo = N3.frac (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee90f356840bbc94 : q11EdgeS003G038082F03AtanPositive.hi = N3.frac (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F03AtanPositive_exact : atanP q11EdgeS003G038082F03AtanMagnitude = q11EdgeS003G038082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082F03AtanMagnitude q11EdgeS003G038082F03AtanReduced q11EdgeS003G038082F03AtanShifted q11EdgeS003G038082F03AtanPositive
    q11EdgeS003G038082F03AtanReduced_exact q11EdgeS003G038082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03AtanMagnitude = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (30502602539312077967781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27746269080462077967780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082F03AtanShifted.lo = N3.frac (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_78c6bc8622f82de8
  have hBridge24 : q11EdgeS003G038082F03AtanShifted.hi = N3.frac (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8bd30149041ee79
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13933533421254753126427057772127433516066844163353414930882402635136727031461628056515154067435911989753418881733786491620215966749678450541054971376062522240803 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F03AtanShifted.hi) = N3.frac (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13933533421113496779984470033876359634233476747139434234754416483458543879443023170480140253215842206917348849589012090732410581760378775958067419846830497943773 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F03AtanShifted.lo) = N3.frac (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082F03AtanPositive.lo = N3.frac (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e6f99b16794004
  have hBridge46 : q11EdgeS003G038082F03AtanPositive.hi = N3.frac (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee90f356840bbc94
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F03AtanShifted.hi) = q11EdgeS003G038082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F03AtanShifted.lo) = q11EdgeS003G038082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082F03AtanValue_exact : atanI q11EdgeS003G038082F03AtanArgument = q11EdgeS003G038082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082F03AtanArgument q11EdgeS003G038082F03AtanMagnitude q11EdgeS003G038082F03AtanPositive q11EdgeS003G038082F03AtanValue
    q11EdgeS003G038082F03AtanMagnitude_exact q11EdgeS003G038082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03AtanArgument = N3.frac (30502602539312077967781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (30502602539312077967781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30502602539312077967781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F03AtanPositive.lo = N3.frac (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8e6f99b16794004
  have hBridge10 : q11EdgeS003G038082F03AtanPositive.hi = N3.frac (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee90f356840bbc94
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1628021809306 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1181195603976330828526034235000296083134539214392937595686935335335065270169575187547072881652711029531663232240545920002953895091712096657486495092109359040112748749737951232 rfl
  have hInt13 : (4366513536479324095955015139526337566521940713113048997740840716831091595062296851050225483602860618686132765068845015938239843970286597560786008390167597092841824186907718057 : Int) * 1099511627776 < ((1628021809306 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1767801994677303382168848362871687993097433604887259473158561858182741667011396118947265144523696025645570581489972947969249931330476053944257175413159479359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G038082F03AtanPositive.lo) = N3.frac (1628021809306) 1099511627776 := root129_rdn_cert (1628021809306 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1628021809308 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1194558316082639972334175056570470009679591070197565201996276457080353854033634691952986397100298391323189755042110433000503877846132350259642065131802191545878453218101428223 rfl
  have hInt17 : (4366513536482018346962393713225383361359163131324996135379080394916715739281390915807239678014337484931511674745945435020122056911568351343224152147088413797560862058477030999 : Int) * 1099511627776 ≤ (1628021809308 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1754439282570994238360707541301514066552381749082631866849220736437453083147336614541351629076108663854044058688408434971699948576055800342101605373466646854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G038082F03AtanPositive.hi) = N3.frac (1628021809308) 1099511627776 := root129_rup_cert (1628021809308 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082F03AtanValue.lo = N3.frac (814010904653) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G038082F03AtanValue.hi = N3.frac (407005452327) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1628021809306 : Int) * 549755813888 = (814010904653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082F03AtanPositive.lo) = q11EdgeS003G038082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1628021809308 : Int) * 274877906944 = (407005452327 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082F03AtanPositive.hi) = q11EdgeS003G038082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082F03 : EV := ⟨⟨((705271465177 : Rat) / 137438953472), ((352635732589 : Rat) / 68719476736)⟩, ⟨((1930860476101 : Rat) / 1099511627776), ((965430238051 : Rat) / 549755813888)⟩, ⟨((814010904653 : Rat) / 549755813888), ((407005452327 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G038082F03AtU_exact : edge q11EdgeS003G038082F03U q11EdgeS003G038082Y = q11EdgeS003G038082F03 := by
  refine q11Edge082_exact q11EdgeS003G038082F03U q11EdgeS003G038082Y q11EdgeS003G038082F03LogArgument q11EdgeS003G038082F03AtanArgument q11EdgeS003G038082F03LogValue q11EdgeS003G038082F03AtanValue q11EdgeS003G038082F03
    q11EdgeS003G038082F03LogArgument_exact q11EdgeS003G038082F03AtanArgument_exact q11EdgeS003G038082F03LogValue_exact q11EdgeS003G038082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F03U = N3.frac (30502602539312077967781) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (30502602539312077967781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30502602539312077967781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082F03LogValue.lo = N3.frac (1930860476101) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G038082F03LogValue.hi = N3.frac (965430238051) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1930860476101 : Int) * (1099511627776 : Int) = (1930860476101 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) = N3.frac (1930860476101) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (965430238051 : Int) * (549755813888 : Int) = (965430238051 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) = N3.frac (965430238051) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082F03AtanValue.lo = N3.frac (814010904653) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G038082F03AtanValue.hi = N3.frac (407005452327) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1930860476101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (831348848325 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) - (1 : Rat)) = N3.frac (831348848325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (232645638922237338081221725388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30502602539312077967781 : Int) * (831348848325 : Int) * (232645638922237338081221725388800 : Int) = (1014332139678892662251093632232673 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) - (1 : Rat))) = N3.frac (1014332139678892662251093632232673) (232645638922237338081221725388800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (814010904653 : Int) * (4543860135199948009398861824 : Int) = (3505758581818470389107890625 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.lo) = N3.frac (3505758581818470389107890625) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (232645638922237338081221725388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (232645638922237338081221725388800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1014332139678892662251093632232673 : Int) * 4543860135199948009398861824 + (3505758581818470389107890625 : Int) * 232645638922237338081221725388800) * (232645638922237338081221725388800 : Int) = (1193826979067998346173417632232673 : Int) * 232645638922237338081221725388800 * 4543860135199948009398861824 := rfl
  have hBridge57 : ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.lo)) = N3.frac (1193826979067998346173417632232673) (232645638922237338081221725388800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((965430238051 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (415674424163 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) - (1 : Rat)) = N3.frac (415674424163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (30502602539312077967781 : Int) * (415674424163 : Int) * (2908070486527966726015271567360000 : Int) = (12679151746001409579408326441892303 : Int) * 5289749399758814845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) - (1 : Rat))) = N3.frac (12679151746001409579408326441892303) (2908070486527966726015271567360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (407005452327 : Int) * (2271930067599974004699430912 : Int) = (1752879290911388580068671875 : Int) * 1057949879951762969 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.hi) = N3.frac (1752879290911388580068671875) (2271930067599974004699430912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((12679151746001409579408326441892303 : Int) * 2271930067599974004699430912 + (1752879290911388580068671875 : Int) * 2908070486527966726015271567360000) * (2908070486527966726015271567360000 : Int) = (14922837238367986961896226441892303 : Int) * 2908070486527966726015271567360000 * 2271930067599974004699430912 := rfl
  have hBridge77 : ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.hi)) = N3.frac (14922837238367986961896226441892303) (2908070486527966726015271567360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (232645638922237338081221725388800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5642171721416 : Int) * 232645638922237338081221725388800 ≤ (1193826979067998346173417632232673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 154528227374008835902687514984448 rfl
  have hInt80 : (1193826979067998346173417632232673 : Int) * 1099511627776 < ((5642171721416 : Int)+1) * 232645638922237338081221725388800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78117411548228502178534210404351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.lo))) = N3.frac (5642171721416) 1099511627776 := root129_rdn_cert (5642171721416 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2908070486527966726015271567360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5642171721424 : Int)-1) * 2908070486527966726015271567360000 < (14922837238367986961896226441892303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1374713209214646118500249662128127 rfl
  have hInt84 : (14922837238367986961896226441892303 : Int) * 1099511627776 ≤ (5642171721424 : Int) * 2908070486527966726015271567360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1533357277313320607515021905231872 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.hi))) = N3.frac (5642171721424) 1099511627776 := root129_rup_cert (5642171721424 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082F03.g.lo = N3.frac (705271465177) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5642171721416 : Int) * 137438953472 = (705271465177 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.lo))) = q11EdgeS003G038082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082F03.g.hi = N3.frac (352635732589) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5642171721424 : Int) * 68719476736 = (352635732589 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F03AtanValue.hi))) = q11EdgeS003G038082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082F03.l.lo = N3.frac (1930860476101) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1930860476101 : Int) * 1099511627776 = (1930860476101 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.lo) = q11EdgeS003G038082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082F03.l.hi = N3.frac (965430238051) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (965430238051 : Int) * 549755813888 = (965430238051 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F03LogValue.hi) = q11EdgeS003G038082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082F03.a.lo = N3.frac (814010904653) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (814010904653 : Int) * 549755813888 = (814010904653 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G038082F03AtanValue.lo = q11EdgeS003G038082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082F03.a.hi = N3.frac (407005452327) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (407005452327 : Int) * 274877906944 = (407005452327 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G038082F03AtanValue.hi = q11EdgeS003G038082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082F03_exact : edge (q11EdgeS003G038082X + frequencyEdge 3) q11EdgeS003G038082Y = q11EdgeS003G038082F03 := by
  rw [q11EdgeS003G038082F03U_exact]
  exact q11EdgeS003G038082F03AtU_exact

end Li2Lean.P0.Q11Data
end
