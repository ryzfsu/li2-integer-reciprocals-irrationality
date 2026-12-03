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
def q11EdgeS003G038082F04U : Rat := ((35792351939070892812781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082F04LogArgument : Rat := ((1288689831466687905374333904455622001916953961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082F04AtanArgument : Rat := ((35792351939070892812781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082F04U_exact : q11EdgeS003G038082X + frequencyEdge 4 = q11EdgeS003G038082F04U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 2 + (9 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (35792351939070892812781 : Int) * 5289749399758814845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G038082X + frequencyEdge 4) = N3.frac (35792351939070892812781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082F04U = N3.frac (35792351939070892812781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (35792351939070892812781 : Int) * 5289749399758814845000 = (35792351939070892812781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X + frequencyEdge 4) = q11EdgeS003G038082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082F04LogArgument_exact : q11EdgeS003G038082F04U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082F04LogArgument := by
  have hBridge1 : q11EdgeS003G038082F04U = N3.frac (35792351939070892812781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (35792351939070892812781 : Int) * (35792351939070892812781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (1281092457330311900731011404455622001916953961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082F04U * q11EdgeS003G038082F04U) = N3.frac (1281092457330311900731011404455622001916953961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04U ^ 2) = (q11EdgeS003G038082F04U * q11EdgeS003G038082F04U) := pow_two q11EdgeS003G038082F04U
  have hBridge8 : (q11EdgeS003G038082F04U ^ 2) = N3.frac (1281092457330311900731011404455622001916953961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1281092457330311900731011404455622001916953961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082F04U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082F04LogArgument = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 = (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082F04U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082F04AtanArgument_exact : q11EdgeS003G038082F04U / q11EdgeS003G038082Y = q11EdgeS003G038082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G038082F04U = N3.frac (35792351939070892812781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (35792351939070892812781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (35792351939070892812781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082F04U / q11EdgeS003G038082Y) = N3.frac (35792351939070892812781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082F04AtanArgument = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35792351939070892812781 : Int) * 2756333458850000000000 = (35792351939070892812781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082F04U / q11EdgeS003G038082Y) = q11EdgeS003G038082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082F04LogK : Int := 6
def q11EdgeS003G038082F04LogDown : Rat := ((395610730363 : Rat) / 549755813888)
def q11EdgeS003G038082F04LogUp : Rat := ((791221460727 : Rat) / 1099511627776)
def q11EdgeS003G038082F04LogY : Rat := ((-154145083525 : Rat) / 945366544251)
theorem q11EdgeS003G038082F04LogK_exact : logRed q11EdgeS003G038082F04LogArgument = q11EdgeS003G038082F04LogK := by
  have hBridge1 : q11EdgeS003G038082F04LogArgument = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11330537648617827016626063831266063349448359 : Int) * 1288689831466687905374333904455622001916953961 + (521829616578519519341258980925371665808287478 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082F04LogArgument.num = (1288689831466687905374333904455622001916953961 : Int) ∧ q11EdgeS003G038082F04LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (-11330537648617827016626063831266063349448359) (521829616578519519341258980925371665808287478) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1288689831466687905374333904455622001916953961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1288689831466687905374333904455622001916953961 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1288689831466687905374333904455622001916953961 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1288689831466687905374333904455622001916953961 : Int) * 1 * (895406358791959742149051400927755968800000000 : Int) = (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082F04LogArgument / pow2z (5 : Int)) = N3.frac (1288689831466687905374333904455622001916953961) (895406358791959742149051400927755968800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (895406358791959742149051400927755968800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 895406358791959742149051400927755968799999999 rfl
  have hInt41 : (4 : Int) * 895406358791959742149051400927755968800000000 < (1288689831466687905374333904455622001916953961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284444059232224747526796109655842130550861882 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G038082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G038082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1288689831466687905374333904455622001916953961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G038082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G038082F04LogDown_exact : rdn (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK) = q11EdgeS003G038082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogArgument = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1790812717583919484298102801855511937600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1288689831466687905374333904455622001916953961 : Int) * 1 * (1790812717583919484298102801855511937600000000 : Int) = (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK) = N3.frac (1288689831466687905374333904455622001916953961) (1790812717583919484298102801855511937600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1790812717583919484298102801855511937600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791221460726 : Int) * 1790812717583919484298102801855511937600000000 ≤ (1288689831466687905374333904455622001916953961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870644502788210185115108019867279333160820736 rfl
  have hInt18 : (1288689831466687905374333904455622001916953961 : Int) * 1099511627776 < ((791221460726 : Int)+1) * 1790812717583919484298102801855511937600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920168214795709299182994781988232604439179263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK)) = N3.frac (791221460726) 1099511627776 := root129_rdn_cert (791221460726 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F04LogDown = N3.frac (395610730363) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791221460726 : Int) * 549755813888 = (395610730363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK)) = q11EdgeS003G038082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F04LogUp_exact : rup (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK) = q11EdgeS003G038082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G038082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogArgument = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1790812717583919484298102801855511937600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1288689831466687905374333904455622001916953961 : Int) * 1 * (1790812717583919484298102801855511937600000000 : Int) = (1288689831466687905374333904455622001916953961 : Int) * 27981448712248741942157856278992374025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK) = N3.frac (1288689831466687905374333904455622001916953961) (1790812717583919484298102801855511937600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1790812717583919484298102801855511937600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791221460727 : Int)-1) * 1790812717583919484298102801855511937600000000 < (1288689831466687905374333904455622001916953961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870644502788210185115108019867279333160820735 rfl
  have hInt18 : (1288689831466687905374333904455622001916953961 : Int) * 1099511627776 ≤ (791221460727 : Int) * 1790812717583919484298102801855511937600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 920168214795709299182994781988232604439179264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK)) = N3.frac (791221460727) 1099511627776 := root129_rup_cert (791221460727 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F04LogUp = N3.frac (791221460727) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791221460727 : Int) * 1099511627776 = (791221460727 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082F04LogArgument / pow2z q11EdgeS003G038082F04LogK)) = q11EdgeS003G038082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F04LogY_exact : logCoordinate q11EdgeS003G038082F04LogDown = q11EdgeS003G038082F04LogY := by
  have hBridge1 : q11EdgeS003G038082F04LogDown = N3.frac (395610730363) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395610730363 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154145083525 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082F04LogDown - (1 : Rat)) = N3.frac (-154145083525) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395610730363 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945366544251 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082F04LogDown + (1 : Rat)) = N3.frac (945366544251) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154145083525 : Int) * 549755813888 * (945366544251 : Int) = (-154145083525 : Int) * 549755813888 * (945366544251 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082F04LogDown - (1 : Rat)) / (q11EdgeS003G038082F04LogDown + (1 : Rat))) = N3.frac (-154145083525) (945366544251) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082F04LogDown = ((q11EdgeS003G038082F04LogDown - (1 : Rat)) / (q11EdgeS003G038082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082F04LogDown = N3.frac (-154145083525) (945366544251) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt23 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154145083525 : Int) * 945366544251 = (-154145083525 : Int) * 945366544251 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082F04LogDown = q11EdgeS003G038082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082F04LogH0 : Rat := ((44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452 : Rat) / 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077)
def q11EdgeS003G038082F04LogH1 : Rat := ((16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359 : Rat) / 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077)
def q11EdgeS003G038082F04LogH2 : Rat := ((56031609862314539975111433651588902213277956068061420493491253113669977952 : Rat) / 274828712291912159119390799625645092723745785667330294835075957702184405385)
def q11EdgeS003G038082F04LogH3 : Rat := ((8971680969159916253248504503132347925478312989511 : Rat) / 61502340139486009605239808526370638796772614254077)
def q11EdgeS003G038082F04LogH4 : Rat := ((1116082588206024487832404 : Rat) / 9830896932879857352661011)
def q11EdgeS003G038082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F04LogP1 : Rat := ((23760706774929226425625 : Rat) / 893717902989077941151001)
def q11EdgeS003G038082F04LogP2 : Rat := ((564571186444167640328718951117579813656640625 : Rat) / 798731690123194929938179331511306997360683302001)
def q11EdgeS003G038082F04LogP3 : Rat := ((13414610414673765489940567318612599659819186397865907479013916015625 : Rat) / 713840811147823789920495583443234007074664378356702064506690799226453001)
def q11EdgeS003G038082F04LogP4 : Rat := ((318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625 : Rat) / 637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001)
def q11EdgeS003G038082F04LogP5 : Rat := ((7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625 : Rat) / 570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001)
def q11EdgeS003G038082F04LogP6 : Rat := ((179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625 : Rat) / 509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001)
theorem q11EdgeS003G038082F04LogH6_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 6 0 = q11EdgeS003G038082F04LogH6 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082F04LogH5_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 5 1 = q11EdgeS003G038082F04LogH5 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 893717902989077941151001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH6)) = q11EdgeS003G038082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 5 0 q11EdgeS003G038082F04LogH6 q11EdgeS003G038082F04LogH5 q11EdgeS003G038082F04LogH6_exact hBridge32
theorem q11EdgeS003G038082F04LogH4_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 4 2 = q11EdgeS003G038082F04LogH4 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH4 = N3.frac (1116082588206024487832404) (9830896932879857352661011) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (1 : Int) * (9830896932879857352661011 : Int) = (23760706774929226425625 : Int) * 893717902989077941151001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH5) = N3.frac (23760706774929226425625) (9830896932879857352661011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9830896932879857352661011 + (23760706774929226425625 : Int) * 9) * (9830896932879857352661011 : Int) = (1116082588206024487832404 : Int) * 9 * 9830896932879857352661011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH5)) = N3.frac (1116082588206024487832404) (9830896932879857352661011) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1116082588206024487832404 : Int) * 9830896932879857352661011 = (1116082588206024487832404 : Int) * 9830896932879857352661011 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH5)) = q11EdgeS003G038082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 4 1 q11EdgeS003G038082F04LogH5 q11EdgeS003G038082F04LogH4 q11EdgeS003G038082F04LogH5_exact hBridge32
theorem q11EdgeS003G038082F04LogH3_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 3 3 = q11EdgeS003G038082F04LogH3 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH3 = N3.frac (8971680969159916253248504503132347925478312989511) (61502340139486009605239808526370638796772614254077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH4 = N3.frac (1116082588206024487832404) (9830896932879857352661011) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9830896932879857352661011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8786048591355144229319972646624376970967516322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (1116082588206024487832404 : Int) * (8786048591355144229319972646624376970967516322011 : Int) = (26518911114967431989790265215424422072970952500 : Int) * 893717902989077941151001 * 9830896932879857352661011 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH4) = N3.frac (26518911114967431989790265215424422072970952500) (8786048591355144229319972646624376970967516322011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8786048591355144229319972646624376970967516322011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (61502340139486009605239808526370638796772614254077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8786048591355144229319972646624376970967516322011 + (26518911114967431989790265215424422072970952500 : Int) * 7) * (61502340139486009605239808526370638796772614254077 : Int) = (8971680969159916253248504503132347925478312989511 : Int) * 7 * 8786048591355144229319972646624376970967516322011 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH4)) = N3.frac (8971680969159916253248504503132347925478312989511) (61502340139486009605239808526370638796772614254077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61502340139486009605239808526370638796772614254077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61502340139486009605239808526370638796772614254077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8971680969159916253248504503132347925478312989511 : Int) * 61502340139486009605239808526370638796772614254077 = (8971680969159916253248504503132347925478312989511 : Int) * 61502340139486009605239808526370638796772614254077 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH4)) = q11EdgeS003G038082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 3 2 q11EdgeS003G038082F04LogH4 q11EdgeS003G038082F04LogH3 q11EdgeS003G038082F04LogH4_exact hBridge32
theorem q11EdgeS003G038082F04LogH2_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 2 4 = q11EdgeS003G038082F04LogH2 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH2 = N3.frac (56031609862314539975111433651588902213277956068061420493491253113669977952) (274828712291912159119390799625645092723745785667330294835075957702184405385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH3 = N3.frac (8971680969159916253248504503132347925478312989511) (61502340139486009605239808526370638796772614254077) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61502340139486009605239808526370638796772614254077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54965742458382431823878159925129018544749157133466058967015191540436881077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (8971680969159916253248504503132347925478312989511 : Int) * (54965742458382431823878159925129018544749157133466058967015191540436881077 : Int) = (213173480786421630246654745291976733705759786919072305295212314646619375 : Int) * 893717902989077941151001 * 61502340139486009605239808526370638796772614254077 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH3) = N3.frac (213173480786421630246654745291976733705759786919072305295212314646619375) (54965742458382431823878159925129018544749157133466058967015191540436881077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54965742458382431823878159925129018544749157133466058967015191540436881077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274828712291912159119390799625645092723745785667330294835075957702184405385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54965742458382431823878159925129018544749157133466058967015191540436881077 + (213173480786421630246654745291976733705759786919072305295212314646619375 : Int) * 5) * (274828712291912159119390799625645092723745785667330294835075957702184405385 : Int) = (56031609862314539975111433651588902213277956068061420493491253113669977952 : Int) * 5 * 54965742458382431823878159925129018544749157133466058967015191540436881077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH3)) = N3.frac (56031609862314539975111433651588902213277956068061420493491253113669977952) (274828712291912159119390799625645092723745785667330294835075957702184405385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (274828712291912159119390799625645092723745785667330294835075957702184405385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274828712291912159119390799625645092723745785667330294835075957702184405385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56031609862314539975111433651588902213277956068061420493491253113669977952 : Int) * 274828712291912159119390799625645092723745785667330294835075957702184405385 = (56031609862314539975111433651588902213277956068061420493491253113669977952 : Int) * 274828712291912159119390799625645092723745785667330294835075957702184405385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH3)) = q11EdgeS003G038082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 2 3 q11EdgeS003G038082F04LogH3 q11EdgeS003G038082F04LogH2 q11EdgeS003G038082F04LogH3_exact hBridge32
theorem q11EdgeS003G038082F04LogH1_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 1 5 = q11EdgeS003G038082F04LogH1 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH1 = N3.frac (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359) (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH2 = N3.frac (56031609862314539975111433651588902213277956068061420493491253113669977952) (274828712291912159119390799625645092723745785667330294835075957702184405385) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (274828712291912159119390799625645092723745785667330294835075957702184405385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (56031609862314539975111433651588902213277956068061420493491253113669977952 : Int) * (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) = (266270130413137669971939414268139791727078484139364665099898106751170767566506950457241903564000 : Int) * 893717902989077941151001 * 274828712291912159119390799625645092723745785667330294835075957702184405385 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH2) = N3.frac (266270130413137669971939414268139791727078484139364665099898106751170767566506950457241903564000) (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 + (266270130413137669971939414268139791727078484139364665099898106751170767566506950457241903564000 : Int) * 3) * (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) = (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359 : Int) * 3 * 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH2)) = N3.frac (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359) (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359 : Int) * 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 = (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359 : Int) * 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH2)) = q11EdgeS003G038082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 1 4 q11EdgeS003G038082F04LogH2 q11EdgeS003G038082F04LogH1 q11EdgeS003G038082F04LogH2_exact hBridge32
theorem q11EdgeS003G038082F04LogH0_exact : hsum (q11EdgeS003G038082F04LogY ^ 2) 0 6 = q11EdgeS003G038082F04LogH0 := by
  have hBridge1 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt2 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge6 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge8 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F04LogH0 = N3.frac (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452) (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F04LogH1 = N3.frac (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359) (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077) := rfl
  have hInt19 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23760706774929226425625 : Int) * (16640892825794228559261098923534564516588765043484477943946179259563796918957883606423419215733359 : Int) * (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) = (395399374906720085817860930432988319576276263517906773805965602959158070998182890135505108855029008697200715946644924375 : Int) * 893717902989077941151001 * 49123868086143272667867478527799274174585059678035339836538843458437878454174129967898531936508077 := rfl
  have hBridge23 : ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH1) = N3.frac (395399374906720085817860930432988319576276263517906773805965602959158070998182890135505108855029008697200715946644924375) (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 + (395399374906720085817860930432988319576276263517906773805965602959158070998182890135505108855029008697200715946644924375 : Int) * 1) * (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) = (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452 : Int) * 1 * 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH1)) = N3.frac (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452) (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452 : Int) * 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 = (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452 : Int) * 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F04LogY ^ 2) * q11EdgeS003G038082F04LogH1)) = q11EdgeS003G038082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 0 5 q11EdgeS003G038082F04LogH1 q11EdgeS003G038082F04LogH0 q11EdgeS003G038082F04LogH1_exact hBridge32
theorem q11EdgeS003G038082F04LogP0_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F04LogP0 := by
  have hBridge1 : q11EdgeS003G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082F04LogP1_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F04LogP1 := by
  have hBridge1 : q11EdgeS003G038082F04LogP1 = N3.frac (23760706774929226425625) (893717902989077941151001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23760706774929226425625 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 1 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP0 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23760706774929226425625 : Int) * 893717902989077941151001 = (23760706774929226425625 : Int) * 893717902989077941151001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP0 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 0 q11EdgeS003G038082F04LogP0 q11EdgeS003G038082F04LogP1 q11EdgeS003G038082F04LogP0_exact hBridge19
theorem q11EdgeS003G038082F04LogP2_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F04LogP2 := by
  have hBridge1 : q11EdgeS003G038082F04LogP2 = N3.frac (564571186444167640328718951117579813656640625) (798731690123194929938179331511306997360683302001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP1 = N3.frac (23760706774929226425625) (893717902989077941151001) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (798731690123194929938179331511306997360683302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23760706774929226425625 : Int) * (23760706774929226425625 : Int) * (798731690123194929938179331511306997360683302001 : Int) = (564571186444167640328718951117579813656640625 : Int) * 893717902989077941151001 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP1 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (564571186444167640328718951117579813656640625) (798731690123194929938179331511306997360683302001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (798731690123194929938179331511306997360683302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (798731690123194929938179331511306997360683302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (564571186444167640328718951117579813656640625 : Int) * 798731690123194929938179331511306997360683302001 = (564571186444167640328718951117579813656640625 : Int) * 798731690123194929938179331511306997360683302001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP1 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 1 q11EdgeS003G038082F04LogP1 q11EdgeS003G038082F04LogP2 q11EdgeS003G038082F04LogP1_exact hBridge19
theorem q11EdgeS003G038082F04LogP3_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F04LogP3 := by
  have hBridge1 : q11EdgeS003G038082F04LogP3 = N3.frac (13414610414673765489940567318612599659819186397865907479013916015625) (713840811147823789920495583443234007074664378356702064506690799226453001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP2 = N3.frac (564571186444167640328718951117579813656640625) (798731690123194929938179331511306997360683302001) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (798731690123194929938179331511306997360683302001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (713840811147823789920495583443234007074664378356702064506690799226453001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (564571186444167640328718951117579813656640625 : Int) * (23760706774929226425625 : Int) * (713840811147823789920495583443234007074664378356702064506690799226453001 : Int) = (13414610414673765489940567318612599659819186397865907479013916015625 : Int) * 798731690123194929938179331511306997360683302001 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP2 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (13414610414673765489940567318612599659819186397865907479013916015625) (713840811147823789920495583443234007074664378356702064506690799226453001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (713840811147823789920495583443234007074664378356702064506690799226453001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (713840811147823789920495583443234007074664378356702064506690799226453001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13414610414673765489940567318612599659819186397865907479013916015625 : Int) * 713840811147823789920495583443234007074664378356702064506690799226453001 = (13414610414673765489940567318612599659819186397865907479013916015625 : Int) * 713840811147823789920495583443234007074664378356702064506690799226453001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP2 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 2 q11EdgeS003G038082F04LogP2 q11EdgeS003G038082F04LogP3 q11EdgeS003G038082F04LogP2_exact hBridge19
theorem q11EdgeS003G038082F04LogP4_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F04LogP4 := by
  have hBridge1 : q11EdgeS003G038082F04LogP4 = N3.frac (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625) (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP3 = N3.frac (13414610414673765489940567318612599659819186397865907479013916015625) (713840811147823789920495583443234007074664378356702064506690799226453001) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (713840811147823789920495583443234007074664378356702064506690799226453001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13414610414673765489940567318612599659819186397865907479013916015625 : Int) * (23760706774929226425625 : Int) * (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 : Int) = (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625 : Int) * 713840811147823789920495583443234007074664378356702064506690799226453001 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP3 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625) (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625 : Int) * 637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 = (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625 : Int) * 637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP3 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 3 q11EdgeS003G038082F04LogP3 q11EdgeS003G038082F04LogP4 q11EdgeS003G038082F04LogP3_exact hBridge19
theorem q11EdgeS003G038082F04LogP5_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F04LogP5 := by
  have hBridge1 : q11EdgeS003G038082F04LogP5 = N3.frac (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625) (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP4 = N3.frac (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625) (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318740624562975099163697468901438363281974914374924000490547773447499083222583160400390625 : Int) * (23760706774929226425625 : Int) * (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 : Int) = (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625 : Int) * 637972312807055489193084136724665898371234541273186231643361603356336083820443246336344570604001 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP4 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625) (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625 : Int) * 570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 = (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625 : Int) * 570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP4 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 4 q11EdgeS003G038082F04LogP4 q11EdgeS003G038082F04LogP5 q11EdgeS003G038082F04LogP4_exact hBridge19
theorem q11EdgeS003G038082F04LogP6_exact : (q11EdgeS003G038082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F04LogP6 := by
  have hBridge1 : q11EdgeS003G038082F04LogP6 = N3.frac (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625) (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001) := rfl
  have hBridge2 : q11EdgeS003G038082F04LogP5 = N3.frac (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625) (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001) := rfl
  have hBridge3 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hInt4 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge8 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge10 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge9.trans hBridge8
  have hInt11 : (570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7573502517498655439556321613324823382563637385820086467866463863631466254204543305802275432101764774322509765625 : Int) * (23760706774929226425625 : Int) * (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 : Int) = (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625 : Int) * 570167277567013704261771658313071153658324879780101596830108487849138378369425511383324580775976878525470801947715755001 * 893717902989077941151001 := rfl
  have hBridge15 : (q11EdgeS003G038082F04LogP5 * (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625) (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625 : Int) * 509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 = (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625 : Int) * 509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 := rfl
  have hBridge19 : (q11EdgeS003G038082F04LogP5 * (q11EdgeS003G038082F04LogY ^ 2)) = q11EdgeS003G038082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04LogY ^ 2) 5 q11EdgeS003G038082F04LogP5 q11EdgeS003G038082F04LogP6 q11EdgeS003G038082F04LogP5_exact hBridge19
def q11EdgeS003G038082F04LogPositive : QI := ⟨((4210953174931 : Rat) / 1099511627776), ((2105476587597 : Rat) / 549755813888)⟩
theorem q11EdgeS003G038082F04LogPositive_exact : logPos q11EdgeS003G038082F04LogArgument q11EdgeS003G038082F04LogK = q11EdgeS003G038082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082F04LogArgument q11EdgeS003G038082F04LogK q11EdgeS003G038082F04LogDown q11EdgeS003G038082F04LogUp q11EdgeS003G038082F04LogY q11EdgeS003G038082F04LogH0 q11EdgeS003G038082F04LogP6 q11EdgeS003G038082F04LogPositive
    q11EdgeS003G038082F04LogDown_exact q11EdgeS003G038082F04LogUp_exact q11EdgeS003G038082F04LogY_exact q11EdgeS003G038082F04LogH0_exact q11EdgeS003G038082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04LogDown = N3.frac (395610730363) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082F04LogUp = N3.frac (791221460727) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082F04LogY = N3.frac (-154145083525) (945366544251) := rfl
  have hBridge7 : q11EdgeS003G038082F04LogH0 = N3.frac (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452) (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077) := rfl
  have hBridge8 : q11EdgeS003G038082F04LogP6 = N3.frac (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625) (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395610730363 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395610730362 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945366544251 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945366544250 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154145083525 : Int) * 1 < (0 : Int) * 945366544251 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154145083524 rfl
  have hBridge16 : q11EdgeS003G038082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082F04LogY) = N3.frac (154145083525) (945366544251) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154145083525) (945366544251))
  have hInt18 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154145083525 : Int) * (44298279747566775313974278620539467151267292006585729729724319167342813205443947266651497828605248655158452465920758059452 : Int) * (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) = (-6828362031702496496287473277664677944591090535955722159261430853273816393861630236123690579856712188202793577469097467105545455728300 : Int) * 945366544251 * 43902880372660055228156417690106478831691015743067822955918353564383655134445764376515992719750219646461251749974113135077 := rfl
  have hBridge22 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0) = N3.frac (-6828362031702496496287473277664677944591090535955722159261430853273816393861630236123690579856712188202793577469097467105545455728300) (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6828362031702496496287473277664677944591090535955722159261430853273816393861630236123690579856712188202793577469097467105545455728300 : Int) * (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) = (-13656724063404992992574946555329355889182181071911444318522861706547632787723260472247381159713424376405587154938194934211090911456600 : Int) * 1 * 41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) = N3.frac (-13656724063404992992574946555329355889182181071911444318522861706547632787723260472247381159713424376405587154938194934211090911456600) (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481729204437689125327472779634673536999842634135330420450729040392163951764416611909609938395943052305422819420397780441302984087645750330321581093368950251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154145083525 : Int) * (179951772577473854512355053122092123577056171323199010799424639259878378101640792927424774767840349053363114311265330374240875244140625 : Int) * (481729204437689125327472779634673536999842634135330420450729040392163951764416611909609938395943052305422819420397780441302984087645750330321581093368950251 : Int) = (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 945366544251 * 509568703660183029185732258480531483797917468615277267341390543528135395215397666654200028540187947609277406976303099732129833076556559661906001 := rfl
  have hBridge32 : ((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) = N3.frac (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125) (481729204437689125327472779634673536999842634135330420450729040392163951764416611909609938395943052305422819420397780441302984087645750330321581093368950251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945366544251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154145083525 : Int) * (-154145083525 : Int) * (893717902989077941151001 : Int) = (23760706774929226425625 : Int) * 945366544251 * 945366544251 := rfl
  have hBridge37 : (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) = N3.frac (23760706774929226425625) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082F04LogY ^ 2) = (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogY) := pow_two q11EdgeS003G038082F04LogY
  have hBridge39 : (q11EdgeS003G038082F04LogY ^ 2) = N3.frac (23760706774929226425625) (893717902989077941151001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 893717902989077941151001 - (23760706774929226425625 : Int) * 1) * (893717902989077941151001 : Int) = (869957196214148714725376 : Int) * 1 * 893717902989077941151001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2)) = N3.frac (869957196214148714725376) (893717902989077941151001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (481729204437689125327472779634673536999842634135330420450729040392163951764416611909609938395943052305422819420397780441302984087645750330321581093368950251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (893717902989077941151001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (468921777918335008915661297452892895958491554964307158024742373994261665558496024646469782431860505402406577976430839163740308654102916944743584124555493376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (869957196214148714725376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 893717902989077941151001 * (468921777918335008915661297452892895958491554964307158024742373994261665558496024646469782431860505402406577976430839163740308654102916944743584124555493376 : Int) = (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 481729204437689125327472779634673536999842634135330420450729040392163951764416611909609938395943052305422819420397780441302984087645750330321581093368950251 * (869957196214148714725376 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))) = N3.frac (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125) (468921777918335008915661297452892895958491554964307158024742373994261665558496024646469782431860505402406577976430839163740308654102916944743584124555493376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (468921777918335008915661297452892895958491554964307158024742373994261665558496024646469782431860505402406577976430839163740308654102916944743584124555493376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * (234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 : Int) = (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 1 * 468921777918335008915661297452892895958491554964307158024742373994261665558496024646469782431860505402406577976430839163740308654102916944743584124555493376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2)))) = N3.frac (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125) (234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G038082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G038082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((791221460727 : Int) * 549755813888 - (395610730363 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791221460726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395610730363 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (791221460726 : Int) = (1 : Int) * 1099511627776 * (395610730363 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) / q11EdgeS003G038082F04LogDown) = N3.frac (1) (791221460726) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13656724063404992992574946555329355889182181071911444318522861706547632787723260472247381159713424376405587154938194934211090911456600 : Int) * 234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 - (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327) * (18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976 : Int) = (-5940382689970930348989562866412712349344760496247621740966139405338884233378210491032976439878512323866829835277299004386235776408472011927952947275815481425 : Int) * 41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 * 234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) = N3.frac (-5940382689970930348989562866412712349344760496247621740966139405338884233378210491032976439878512323866829835277299004386235776408472011927952947275815481425) (18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5940382689970930348989562866412712349344760496247621740966139405338884233378210491032976439878512323866829835277299004386235776408472011927952947275815481425 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976) * (8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000 : Int) = (32969458112604135840505811156763471053248339774917835691597290586629656413159988571432240071388145747039394219578054579352011789632644448902998228935181784198758128294294651 : Int) * 18053488449855897843252959951936376494401924866125825583952581398779074124002096948889086623626629457992653252092587307804001883182962302372627988795386494976 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogK : Rat) * L2.lo)) = N3.frac (32969458112604135840505811156763471053248339774917835691597290586629656413159988571432240071388145747039394219578054579352011789632644448902998228935181784198758128294294651) (8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13656724063404992992574946555329355889182181071911444318522861706547632787723260472247381159713424376405587154938194934211090911456600 : Int) * 234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 + (27738681014426511837310667807960702411529945302231221289874688040656946773818950965345121169743063088695811937664117198974079222977161407470703125 : Int) * 41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327) * (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) = (-1980127561899724490922626681155623168972937441624003388140843775566060758372346895954952663738454554575466039872714655328653909255487937196490030175109066725 : Int) * 41504314300566691471429037945383685725341619415628064696950421817266964289199145062811125656704939863073280528048753613216251060792327 * 234460888959167504457830648726446447979245777482153579012371186997130832779248012323234891215930252701203288988215419581870154327051458472371792062277746688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) = N3.frac (-1980127561899724490922626681155623168972937441624003388140843775566060758372346895954952663738454554575466039872714655328653909255487937196490030175109066725) (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791221460726 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1980127561899724490922626681155623168972937441624003388140843775566060758372346895954952663738454554575466039872714655328653909255487937196490030175109066725 : Int) * 791221460726 + (1 : Int) * 6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992) * (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) = (-1980127561892118744893236214845790215954903693811212591604617592348005325299768058633424761271214718819924952306483339790759380937095376911398687143098920933 : Int) * 6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 * 791221460726 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) / q11EdgeS003G038082F04LogDown)) = N3.frac (-1980127561892118744893236214845790215954903693811212591604617592348005325299768058633424761271214718819924952306483339790759380937095376911398687143098920933) (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1980127561892118744893236214845790215954903693811212591604617592348005325299768058633424761271214718819924952306483339790759380937095376911398687143098920933 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992) * (2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000 : Int) = (10989819371550649452305891995684830973116784005192771145728959930073925720398254101448320028146215022213546302235311679674648250224021431024297307166018619781530662250742743 : Int) * 6017829483285299281084319983978792164800641622041941861317527132926358041334032316296362207875543152664217750697529102601333961060987434124209329598462164992 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) / q11EdgeS003G038082F04LogDown)) + ((q11EdgeS003G038082F04LogK : Rat) * L2.hi)) = N3.frac (10989819371550649452305891995684830973116784005192771145728959930073925720398254101448320028146215022213546302235311679674648250224021431024297307166018619781530662250742743) (2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4210953174931 : Int) * 8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000 ≤ (32969458112604135840505811156763471053248339774917835691597290586629656413159988571432240071388145747039394219578054579352011789632644448902998228935181784198758128294294651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5304622276237198080970525430432990287257559939673233701527185819171498423129701989635526513628813492796749457972959178277395258486338700498739378254777558570954094779826176 rfl
  have hInt115 : (32969458112604135840505811156763471053248339774917835691597290586629656413159988571432240071388145747039394219578054579352011789632644448902998228935181784198758128294294651 : Int) * 1099511627776 < ((4210953174931 : Int)+1) * 8608574128082226678492050147979915854645693238318360130287447642697846471787498926586669265569033364292456270262044576551438275901299620806039804837888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3303951851845028597521524717546925567388133298645126428760261823526348048657796936951142751940219871495706812289085398274043017414960920307300426583110441429045905220173823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogK : Rat) * L2.lo))) = N3.frac (4210953174931) 1099511627776 := root129_rdn_cert (4210953174931 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4210953175194 : Int)-1) * 2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000 < (10989819371550649452305891995684830973116784005192771145728959930073925720398254101448320028146215022213546302235311679674648250224021431024297307166018619781530662250742743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483958006256674236340276818642543722588290301098303215648017823997514313839210169604883039629027075940295045315804351533556246087305150665763366411483952169429220949229567 rfl
  have hInt119 : (10989819371550649452305891995684830973116784005192771145728959930073925720398254101448320028146215022213546302235311679674648250224021431024297307166018619781530662250742743 : Int) * 1099511627776 ≤ (4210953175194 : Int) * 2869524709360742226164016715993305284881897746106120043429149214232615490595832975528889755189677788097485423420681525517146091967099873602013268279296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2385566703104067989823739897350761562293607445007816827781131390235101176756622805924006715560650712157190378104877173983589845879794722936249901867812047830570779050770432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) / q11EdgeS003G038082F04LogDown)) + ((q11EdgeS003G038082F04LogK : Rat) * L2.hi))) = N3.frac (4210953175194) 1099511627776 := root129_rup_cert (4210953175194 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082F04LogPositive.lo = N3.frac (4210953174931) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082F04LogPositive.hi = N3.frac (2105476587597) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4210953174931 : Int) * 1099511627776 = (4210953174931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogK : Rat) * L2.lo))) = q11EdgeS003G038082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4210953175194 : Int) * 549755813888 = (2105476587597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082F04LogY * q11EdgeS003G038082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F04LogY) * q11EdgeS003G038082F04LogP6) / ((1 : Rat) - (q11EdgeS003G038082F04LogY ^ 2))))) + ((q11EdgeS003G038082F04LogUp - q11EdgeS003G038082F04LogDown) / q11EdgeS003G038082F04LogDown)) + ((q11EdgeS003G038082F04LogK : Rat) * L2.hi))) = q11EdgeS003G038082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082F04LogValue : QI := ⟨((4210953174931 : Rat) / 1099511627776), ((2105476587597 : Rat) / 549755813888)⟩
theorem q11EdgeS003G038082F04LogValue_exact : logI q11EdgeS003G038082F04LogArgument = q11EdgeS003G038082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082F04LogArgument q11EdgeS003G038082F04LogK q11EdgeS003G038082F04LogPositive q11EdgeS003G038082F04LogValue q11EdgeS003G038082F04LogK_exact q11EdgeS003G038082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04LogArgument = N3.frac (1288689831466687905374333904455622001916953961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (1288689831466687905374333904455622001916953961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288689831466687905374333904455622001916953960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F04LogPositive.lo = N3.frac (4210953174931) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082F04LogPositive.hi = N3.frac (2105476587597) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G038082F04LogValue.lo = N3.frac (4210953174931) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082F04LogValue.hi = N3.frac (2105476587597) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4210953174931 : Int) * 1099511627776 = (4210953174931 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082F04LogPositive.lo = q11EdgeS003G038082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2105476587597 : Int) * 549755813888 = (2105476587597 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G038082F04LogPositive.hi = q11EdgeS003G038082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082F04AtanMagnitude : Rat := ((35792351939070892812781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082F04AtanReduced : Rat := ((2756333458850000000000 : Rat) / 35792351939070892812781)
def q11EdgeS003G038082F04AtanRatio : Rat := ((2756333458850000000000 : Rat) / 35792351939070892812781)
def q11EdgeS003G038082F04AtanDown : Rat := ((42336148979 : Rat) / 549755813888)
def q11EdgeS003G038082F04AtanUp : Rat := ((84672297959 : Rat) / 1099511627776)
def q11EdgeS003G038082F04AtanIndex : Nat := 0
theorem q11EdgeS003G038082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082F04AtanArgument = q11EdgeS003G038082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082F04AtanArgument = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (35792351939070892812781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35792351939070892812781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082F04AtanMagnitude = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35792351939070892812781 : Int) * 2756333458850000000000 = (35792351939070892812781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082F04AtanArgument = q11EdgeS003G038082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082F04AtanMagnitude = q11EdgeS003G038082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G038082F04AtanMagnitude = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (35792351939070892812781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33036018480220892812780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (35792351939070892812781 : Int) = (2756333458850000000000 : Int) * 1 * (35792351939070892812781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082F04AtanMagnitude) = N3.frac (2756333458850000000000) (35792351939070892812781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082F04AtanReduced = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hInt14 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 35792351939070892812781 = (2756333458850000000000 : Int) * 35792351939070892812781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082F04AtanMagnitude) = q11EdgeS003G038082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082F04AtanIndex_exact : atIdx q11EdgeS003G038082F04AtanReduced = q11EdgeS003G038082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G038082F04AtanReduced = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (35792351939070892812781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35792351939070892812780 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2756333458850000000000 : Int) * 8 < (1 : Int) * 35792351939070892812781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13741684268270892812780 rfl
  have hBridge13 : q11EdgeS003G038082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G038082F04AtanIndex]
theorem q11EdgeS003G038082F04AtanRatio_exact : (q11EdgeS003G038082F04AtanReduced - (q11EdgeS003G038082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082F04AtanReduced * ((q11EdgeS003G038082F04AtanIndex : Rat) / 4)) = q11EdgeS003G038082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G038082F04AtanReduced = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G038082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G038082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G038082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 1 - (0 : Int) * 35792351939070892812781) * (35792351939070892812781 : Int) = (2756333458850000000000 : Int) * 35792351939070892812781 * 1 := rfl
  have hBridge16 : (q11EdgeS003G038082F04AtanReduced - ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2756333458850000000000) (35792351939070892812781) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 35792351939070892812781 * 1 := rfl
  have hBridge22 : (q11EdgeS003G038082F04AtanReduced * ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082F04AtanReduced * ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2756333458850000000000 : Int) * 1 * (35792351939070892812781 : Int) = (2756333458850000000000 : Int) * 35792351939070892812781 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F04AtanReduced - ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F04AtanReduced * ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2756333458850000000000) (35792351939070892812781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082F04AtanRatio = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hInt35 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (35792351939070892812781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2756333458850000000000 : Int) * 35792351939070892812781 = (2756333458850000000000 : Int) * 35792351939070892812781 := rfl
  have hBridge38 : ((q11EdgeS003G038082F04AtanReduced - ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F04AtanReduced * ((q11EdgeS003G038082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082F04AtanDown_exact : rdn q11EdgeS003G038082F04AtanRatio = q11EdgeS003G038082F04AtanDown := by
  have hBridge1 : q11EdgeS003G038082F04AtanRatio = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hInt2 : 0 < (35792351939070892812781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84672297958 : Int) * 35792351939070892812781 ≤ (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31006115088726457398802 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 < ((84672297958 : Int)+1) * 35792351939070892812781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4786236850344435413978 rfl
  have hBridge5 : (rdn q11EdgeS003G038082F04AtanRatio) = N3.frac (84672297958) 1099511627776 := root129_rdn_cert (84672297958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84672297958 : Int) * 549755813888 = (42336148979 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082F04AtanRatio) = q11EdgeS003G038082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082F04AtanUp_exact : rup q11EdgeS003G038082F04AtanRatio = q11EdgeS003G038082F04AtanUp := by
  have hBridge1 : q11EdgeS003G038082F04AtanRatio = N3.frac (2756333458850000000000) (35792351939070892812781) := rfl
  have hInt2 : 0 < (35792351939070892812781 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84672297959 : Int)-1) * 35792351939070892812781 < (2756333458850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31006115088726457398801 rfl
  have hInt4 : (2756333458850000000000 : Int) * 1099511627776 ≤ (84672297959 : Int) * 35792351939070892812781 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4786236850344435413979 rfl
  have hBridge5 : (rup q11EdgeS003G038082F04AtanRatio) = N3.frac (84672297959) 1099511627776 := root129_rup_cert (84672297959 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F04AtanUp = N3.frac (84672297959) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84672297959 : Int) * 1099511627776 = (84672297959 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082F04AtanRatio) = q11EdgeS003G038082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082F04AtanH0 : Rat := ((8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G038082F04AtanH1 : Rat := ((9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G038082F04AtanH2 : Rat := ((19050971411183228850729385427458496076980107271911324533768730870578701917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G038082F04AtanH3 : Rat := ((9001532530724701510782705836971791468628413533359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G038082F04AtanH4 : Rat := ((3308414858346881485760015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G038082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F04AtanP1 : Rat := ((1792349510372082742441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G038082F04AtanP2 : Rat := ((3212516767331044742325610675042415542638481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G038082F04AtanP3 : Rat := ((5757952854987904100621615597705230135224312776596359179498472121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G038082F04AtanP4 : Rat := ((10320263980383105859806028355597326701744794160262523415773617237026666799751061987361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G038082F04AtanP5 : Rat := ((18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G038082F04AtanP6 : Rat := ((33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G038082F04AtanH6_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 6 0 = q11EdgeS003G038082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082F04AtanH5_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 5 1 = q11EdgeS003G038082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1792349510372082742441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH6)) = q11EdgeS003G038082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 5 0 q11EdgeS003G038082F04AtanH6 q11EdgeS003G038082F04AtanH5 q11EdgeS003G038082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_308dd1d0192dbf1b : q11EdgeS003G038082F04AtanH4 = N3.frac (3308414858346881485760015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanH4_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 4 2 = q11EdgeS003G038082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH4 = N3.frac (3308414858346881485760015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_308dd1d0192dbf1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1792349510372082742441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1792349510372082742441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH5) = N3.frac (-1792349510372082742441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1792349510372082742441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3308414858346881485760015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH5)) = N3.frac (3308414858346881485760015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3308414858346881485760015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3308414858346881485760015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH5)) = q11EdgeS003G038082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 4 1 q11EdgeS003G038082F04AtanH5 q11EdgeS003G038082F04AtanH4 q11EdgeS003G038082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_126252a76f107495 : q11EdgeS003G038082F04AtanH3 = N3.frac (9001532530724701510782705836971791468628413533359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanH3_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 3 3 = q11EdgeS003G038082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH3 = N3.frac (9001532530724701510782705836971791468628413533359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_126252a76f107495
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH4 = N3.frac (3308414858346881485760015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_308dd1d0192dbf1b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1792349510372082742441 : Int) * (3308414858346881485760015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5929835751465756514656295065744245070381296615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH4) = N3.frac (-5929835751465756514656295065744245070381296615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5929835751465756514656295065744245070381296615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9001532530724701510782705836971791468628413533359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH4)) = N3.frac (9001532530724701510782705836971791468628413533359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9001532530724701510782705836971791468628413533359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9001532530724701510782705836971791468628413533359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH4)) = q11EdgeS003G038082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 3 2 q11EdgeS003G038082F04AtanH4 q11EdgeS003G038082F04AtanH3 q11EdgeS003G038082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1288101284ad47f3 : q11EdgeS003G038082F04AtanH2 = N3.frac (19050971411183228850729385427458496076980107271911324533768730870578701917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanH2_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 2 4 = q11EdgeS003G038082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH2 = N3.frac (19050971411183228850729385427458496076980107271911324533768730870578701917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1288101284ad47f3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH3 = N3.frac (9001532530724701510782705836971791468628413533359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_126252a76f107495
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1792349510372082742441 : Int) * (9001532530724701510782705836971791468628413533359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-16133892424042793607951564554683695442873359788997399428357255558589319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH3) = N3.frac (-16133892424042793607951564554683695442873359788997399428357255558589319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-16133892424042793607951564554683695442873359788997399428357255558589319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19050971411183228850729385427458496076980107271911324533768730870578701917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH3)) = N3.frac (19050971411183228850729385427458496076980107271911324533768730870578701917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19050971411183228850729385427458496076980107271911324533768730870578701917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19050971411183228850729385427458496076980107271911324533768730870578701917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH3)) = q11EdgeS003G038082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 2 3 q11EdgeS003G038082F04AtanH3 q11EdgeS003G038082F04AtanH2 q11EdgeS003G038082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7454699597e745b7 : q11EdgeS003G038082F04AtanH1 = N3.frac (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanH1_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 1 5 = q11EdgeS003G038082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH1 = N3.frac (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7454699597e745b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH2 = N3.frac (19050971411183228850729385427458496076980107271911324533768730870578701917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1288101284ad47f3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792349510372082742441 : Int) * (19050971411183228850729385427458496076980107271911324533768730870578701917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-34145999280946806439660820761031078341907475833585897454686495749493044892947991520003223959397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH2) = N3.frac (-34145999280946806439660820761031078341907475833585897454686495749493044892947991520003223959397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-34145999280946806439660820761031078341907475833585897454686495749493044892947991520003223959397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH2)) = N3.frac (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH2)) = q11EdgeS003G038082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 1 4 q11EdgeS003G038082F04AtanH2 q11EdgeS003G038082F04AtanH1 q11EdgeS003G038082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7fa6966304594c3f : q11EdgeS003G038082F04AtanH0 = N3.frac (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanH0_exact : hsum (-q11EdgeS003G038082F04AtanDown ^ 2) 0 6 = q11EdgeS003G038082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge8 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (-1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F04AtanH0 = N3.frac (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7fa6966304594c3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F04AtanH1 = N3.frac (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7454699597e745b7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1792349510372082742441 : Int) * (9602826760440346729366003517621127876213263318392718591954817633292162358531426365028907754211483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-17211621842263188960819726955313932332646705292807148141543738217110683474311619198714047764279559924853148962133650003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH1) = N3.frac (-17211621842263188960819726955313932332646705292807148141543738217110683474311619198714047764279559924853148962133650003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-17211621842263188960819726955313932332646705292807148141543738217110683474311619198714047764279559924853148962133650003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH1)) = N3.frac (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F04AtanDown ^ 2)) * q11EdgeS003G038082F04AtanH1)) = q11EdgeS003G038082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F04AtanDown ^ 2) 0 5 q11EdgeS003G038082F04AtanH1 q11EdgeS003G038082F04AtanH0 q11EdgeS003G038082F04AtanH1_exact hBridge33
theorem q11EdgeS003G038082F04AtanP0_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_261670f5f051f015 : q11EdgeS003G038082F04AtanP1 = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP1_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP1 = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_261670f5f051f015
  have hBridge2 : q11EdgeS003G038082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP0 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1792349510372082742441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1792349510372082742441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP0 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 0 q11EdgeS003G038082F04AtanP0 q11EdgeS003G038082F04AtanP1 q11EdgeS003G038082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc75311bbd347094 : q11EdgeS003G038082F04AtanP2 = N3.frac (3212516767331044742325610675042415542638481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP2_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP2 = N3.frac (3212516767331044742325610675042415542638481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc75311bbd347094
  have hBridge2 : q11EdgeS003G038082F04AtanP1 = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_261670f5f051f015
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1792349510372082742441 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3212516767331044742325610675042415542638481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP1 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (3212516767331044742325610675042415542638481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3212516767331044742325610675042415542638481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3212516767331044742325610675042415542638481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP1 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 1 q11EdgeS003G038082F04AtanP1 q11EdgeS003G038082F04AtanP2 q11EdgeS003G038082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4e7f029fb9934108 : q11EdgeS003G038082F04AtanP3 = N3.frac (5757952854987904100621615597705230135224312776596359179498472121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP3_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP3 = N3.frac (5757952854987904100621615597705230135224312776596359179498472121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e7f029fb9934108
  have hBridge2 : q11EdgeS003G038082F04AtanP2 = N3.frac (3212516767331044742325610675042415542638481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc75311bbd347094
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3212516767331044742325610675042415542638481 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (5757952854987904100621615597705230135224312776596359179498472121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP2 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (5757952854987904100621615597705230135224312776596359179498472121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5757952854987904100621615597705230135224312776596359179498472121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (5757952854987904100621615597705230135224312776596359179498472121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP2 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 2 q11EdgeS003G038082F04AtanP2 q11EdgeS003G038082F04AtanP3 q11EdgeS003G038082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_46c88594a5094c98 : q11EdgeS003G038082F04AtanP4 = N3.frac (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP4_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP4 = N3.frac (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46c88594a5094c98
  have hBridge2 : q11EdgeS003G038082F04AtanP3 = N3.frac (5757952854987904100621615597705230135224312776596359179498472121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_4e7f029fb9934108
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5757952854987904100621615597705230135224312776596359179498472121 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP3 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP3 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 3 q11EdgeS003G038082F04AtanP3 q11EdgeS003G038082F04AtanP4 q11EdgeS003G038082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_da92e60cd1789bf7 : q11EdgeS003G038082F04AtanP5 = N3.frac (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP5_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP5 = N3.frac (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da92e60cd1789bf7
  have hBridge2 : q11EdgeS003G038082F04AtanP4 = N3.frac (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_46c88594a5094c98
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10320263980383105859806028355597326701744794160262523415773617237026666799751061987361 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP4 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP4 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 4 q11EdgeS003G038082F04AtanP4 q11EdgeS003G038082F04AtanP5 q11EdgeS003G038082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8743ee94fb190bc7 : q11EdgeS003G038082F04AtanP6 = N3.frac (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanP6_exact : (q11EdgeS003G038082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G038082F04AtanP6 = N3.frac (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8743ee94fb190bc7
  have hBridge2 : q11EdgeS003G038082F04AtanP5 = N3.frac (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_da92e60cd1789bf7
  have hBridge3 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42336148979 : Int) * (42336148979 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1792349510372082742441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F04AtanDown ^ 2) = (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanDown) := pow_two q11EdgeS003G038082F04AtanDown
  have hBridge10 : (q11EdgeS003G038082F04AtanDown ^ 2) = N3.frac (1792349510372082742441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18497520092150301524637480272342818574037060830070835586470890502768326474634595386526614663469468560288201 : Int) * (1792349510372082742441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F04AtanP5 * (q11EdgeS003G038082F04AtanDown ^ 2)) = N3.frac (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F04AtanP5 * (q11EdgeS003G038082F04AtanDown ^ 2)) = q11EdgeS003G038082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F04AtanDown ^ 2) 5 q11EdgeS003G038082F04AtanP5 q11EdgeS003G038082F04AtanP6 q11EdgeS003G038082F04AtanP5_exact hBridge19
def q11EdgeS003G038082F04AtanSeries : QI := ⟨((1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Rat) / (45045 * 2 ^ 507)), ((1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G038082F04AtanShifted : QI := ⟨((1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Rat) / (45045 * 2 ^ 507)), ((1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G038082F04AtanPositive : QI := ⟨((537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G038082F04AtanValue : QI := ⟨((410650828747 : Rat) / 274877906944), ((821301657495 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_9018c43266ae11cc : q11EdgeS003G038082F04AtanSeries.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0a109193e3bdd89 : q11EdgeS003G038082F04AtanSeries.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanSeries_exact : atser q11EdgeS003G038082F04AtanRatio = q11EdgeS003G038082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082F04AtanRatio q11EdgeS003G038082F04AtanDown q11EdgeS003G038082F04AtanUp q11EdgeS003G038082F04AtanH0 q11EdgeS003G038082F04AtanP6 q11EdgeS003G038082F04AtanSeries
    q11EdgeS003G038082F04AtanDown_exact q11EdgeS003G038082F04AtanUp_exact q11EdgeS003G038082F04AtanH0_exact q11EdgeS003G038082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04AtanDown = N3.frac (42336148979) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082F04AtanUp = N3.frac (84672297959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082F04AtanH0 = N3.frac (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7fa6966304594c3f
  have hBridge7 : q11EdgeS003G038082F04AtanP6 = N3.frac (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8743ee94fb190bc7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (42336148979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42336148979 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (42336148979 : Int) * (8720577272270176521154180205652533865081836275325610304942669807108420576572909805988513636918999332580424674168305866157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (369195658581711638738211318215118531620947306579071499604150489007747286735179786801859699695375870299726427504676930069662386203703 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) = N3.frac (369195658581711638738211318215118531620947306579071499604150489007747286735179786801859699695375870299726427504676930069662386203703) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42336148979 : Int) * (33154021080263355788281023921820494611263576199757078023125559607206969135416804687243304068821546079412326682916371773414238641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) = N3.frac (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat)) = N3.frac (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((369195658581711638738211318215118531620947306579071499604150489007747286735179786801859699695375870299726427504676930069662386203703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) - ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat))) = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((369195658581711638738211318215118531620947306579071499604150489007747286735179786801859699695375870299726427504676930069662386203703 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (1403613575706935947207147411072855308757921453429234318796770498753458967404060668499278021877825843783113627216964409597415638585234497539 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1450573033484445132244505404664941961673270371045980796243044092539598031522894328378332732094859617211685827659699327267891105578922637540803794418635524251 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) + ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat))) = N3.frac (1450573033484445132244505404664941961673270371045980796243044092539598031522894328378332732094859617211685827659699327267891105578922637540803794418635524251) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((84672297959 : Int) * 549755813888 - (42336148979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G038082F04AtanUp - q11EdgeS003G038082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1450573033484445132244505404664941961673270371045980796243044092539598031522894328378332732094859617211685827659699327267891105578922637540803794418635524251 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) + ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F04AtanUp - q11EdgeS003G038082F04AtanDown)) = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082F04AtanSeries.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9018c43266ae11cc
  have hBridge52 : q11EdgeS003G038082F04AtanSeries.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a109193e3bdd89
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) - ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat))) = q11EdgeS003G038082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanH0) + ((q11EdgeS003G038082F04AtanDown * q11EdgeS003G038082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F04AtanUp - q11EdgeS003G038082F04AtanDown)) = q11EdgeS003G038082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_40c6d7d20aea4c2c : q11EdgeS003G038082F04AtanShifted.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5edc7698bf829a11 : q11EdgeS003G038082F04AtanShifted.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanShifted_exact : atanS q11EdgeS003G038082F04AtanReduced = q11EdgeS003G038082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082F04AtanReduced q11EdgeS003G038082F04AtanRatio q11EdgeS003G038082F04AtanIndex q11EdgeS003G038082F04AtanSeries q11EdgeS003G038082F04AtanShifted
    q11EdgeS003G038082F04AtanIndex_exact q11EdgeS003G038082F04AtanRatio_exact q11EdgeS003G038082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04AtanSeries.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9018c43266ae11cc
  have hBridge5 : q11EdgeS003G038082F04AtanSeries.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f0a109193e3bdd89
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G038082F04AtanSeries.lo) = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G038082F04AtanSeries.hi) = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G038082F04AtanShifted.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c6d7d20aea4c2c
  have hBridge17 : q11EdgeS003G038082F04AtanShifted.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5edc7698bf829a11
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G038082F04AtanSeries.lo) = q11EdgeS003G038082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G038082F04AtanSeries.hi) = q11EdgeS003G038082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G038082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_0dc1f43794be876c : q11EdgeS003G038082F04AtanPositive.lo = N3.frac (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d5485614ad03829f : q11EdgeS003G038082F04AtanPositive.hi = N3.frac (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F04AtanPositive_exact : atanP q11EdgeS003G038082F04AtanMagnitude = q11EdgeS003G038082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082F04AtanMagnitude q11EdgeS003G038082F04AtanReduced q11EdgeS003G038082F04AtanShifted q11EdgeS003G038082F04AtanPositive
    q11EdgeS003G038082F04AtanReduced_exact q11EdgeS003G038082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04AtanMagnitude = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (35792351939070892812781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33036018480220892812780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082F04AtanShifted.lo = N3.frac (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_40c6d7d20aea4c2c
  have hBridge24 : q11EdgeS003G038082F04AtanShifted.hi = N3.frac (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5edc7698bf829a11
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1450573033501610557470211443490940990874446295880263706806562601510600317319564844732719492636646627515945470706683507457388635037946740820158474693491706011 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F04AtanShifted.hi) = N3.frac (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1450573033484435405202425755598827816141711636158691103847371827945768769903337966907688621954426917214994214326601910290454492015564127450428398743567578981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F04AtanShifted.lo) = N3.frac (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082F04AtanPositive.lo = N3.frac (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dc1f43794be876c
  have hBridge46 : q11EdgeS003G038082F04AtanPositive.hi = N3.frac (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5485614ad03829f
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F04AtanShifted.hi) = q11EdgeS003G038082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F04AtanShifted.lo) = q11EdgeS003G038082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082F04AtanValue_exact : atanI q11EdgeS003G038082F04AtanArgument = q11EdgeS003G038082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082F04AtanArgument q11EdgeS003G038082F04AtanMagnitude q11EdgeS003G038082F04AtanPositive q11EdgeS003G038082F04AtanValue
    q11EdgeS003G038082F04AtanMagnitude_exact q11EdgeS003G038082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04AtanArgument = N3.frac (35792351939070892812781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (35792351939070892812781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35792351939070892812781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F04AtanPositive.lo = N3.frac (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0dc1f43794be876c
  have hBridge10 : q11EdgeS003G038082F04AtanPositive.hi = N3.frac (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d5485614ad03829f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1642603314988 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 93281834740163563075799160987934040627112877520109952700953513049284858261496863488318192383719140143315905854075624508478202247962102729281710066986065742201263275114496 rfl
  have hInt13 : (537795722559505949266341941836867695503143838995983167405887580425841324616181435978055879982361014983882920581256264751199813094148833108919798916609486055234159417288721 : Int) * 1099511627776 < ((1642603314988 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 266703223689235144284415999885110890553547867020929728554600343581306808874852172948978929952268049209373768673575604492034960157090161748470202836489134257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G038082F04AtanPositive.lo) = N3.frac (1642603314988) 1099511627776 := root129_rdn_cert (1642603314988 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1642603314990 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 93485827576716552902526499798630898056183095209969726883448979552554565692021105435948836972645716677644458690021913603149697380277344313344937467135807210190240871350271 rfl
  have hInt17 : (537795722559833539300104942535892458028224918533441131223457578285448980210421296284177719365906142702021998210683728720098693577046767395892619167987243086660699743524847 : Int) * 1099511627776 ≤ (1642603314990 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266499230852682154457688661074414033124477649331069954372104877078037101444327931001348285363341472675045215837629315397363465024774920164406975436339392789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G038082F04AtanPositive.hi) = N3.frac (1642603314990) 1099511627776 := root129_rup_cert (1642603314990 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082F04AtanValue.lo = N3.frac (410650828747) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G038082F04AtanValue.hi = N3.frac (821301657495) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642603314988 : Int) * 274877906944 = (410650828747 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082F04AtanPositive.lo) = q11EdgeS003G038082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642603314990 : Int) * 549755813888 = (821301657495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082F04AtanPositive.hi) = q11EdgeS003G038082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082F04 : EV := ⟨⟨((3831317070913 : Rat) / 549755813888), ((3831317071359 : Rat) / 549755813888)⟩, ⟨((4210953174931 : Rat) / 2199023255552), ((2105476587597 : Rat) / 1099511627776)⟩, ⟨((410650828747 : Rat) / 274877906944), ((821301657495 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G038082F04AtU_exact : edge q11EdgeS003G038082F04U q11EdgeS003G038082Y = q11EdgeS003G038082F04 := by
  refine q11Edge082_exact q11EdgeS003G038082F04U q11EdgeS003G038082Y q11EdgeS003G038082F04LogArgument q11EdgeS003G038082F04AtanArgument q11EdgeS003G038082F04LogValue q11EdgeS003G038082F04AtanValue q11EdgeS003G038082F04
    q11EdgeS003G038082F04LogArgument_exact q11EdgeS003G038082F04AtanArgument_exact q11EdgeS003G038082F04LogValue_exact q11EdgeS003G038082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F04U = N3.frac (35792351939070892812781) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (35792351939070892812781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35792351939070892812781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082F04LogValue.lo = N3.frac (4210953174931) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082F04LogValue.hi = N3.frac (2105476587597) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4210953174931 : Int) * (2199023255552 : Int) = (4210953174931 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) = N3.frac (4210953174931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2105476587597 : Int) * (1099511627776 : Int) = (2105476587597 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) = N3.frac (2105476587597) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082F04AtanValue.lo = N3.frac (410650828747) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G038082F04AtanValue.hi = N3.frac (821301657495) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4210953174931 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2011929919379 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) - (1 : Rat)) = N3.frac (2011929919379) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (35792351939070892812781 : Int) * (2011929919379 : Int) * (11632281946111866904061086269440000 : Int) = (72011703751159695696984027870782999 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) - (1 : Rat))) = N3.frac (72011703751159695696984027870782999) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (410650828747 : Int) * (2271930067599974004699430912 : Int) = (1768579092468496127438984375 : Int) * 1057949879951762969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.lo) = N3.frac (1768579092468496127438984375) (2271930067599974004699430912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((72011703751159695696984027870782999 : Int) * 2271930067599974004699430912 + (1768579092468496127438984375 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (81066828704598395869471627870782999 : Int) * 11632281946111866904061086269440000 * 2271930067599974004699430912 := rfl
  have hBridge57 : ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.lo)) = N3.frac (81066828704598395869471627870782999) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2105476587597 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1005964959821 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) - (1 : Rat)) = N3.frac (1005964959821) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (35792351939070892812781 : Int) * (1005964959821 : Int) * (5816140973055933452030543134720000 : Int) = (36005851880286542128479836340272201 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) - (1 : Rat))) = N3.frac (36005851880286542128479836340272201) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (821301657495 : Int) * (4543860135199948009398861824 : Int) = (3537158184941299025907421875 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.hi) = N3.frac (3537158184941299025907421875) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((36005851880286542128479836340272201 : Int) * 4543860135199948009398861824 + (3537158184941299025907421875 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (40533414357011404881641336340272201 : Int) * 5816140973055933452030543134720000 * 4543860135199948009398861824 := rfl
  have hBridge77 : ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.hi)) = N3.frac (40533414357011404881641336340272201) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7662634141826 : Int) * 11632281946111866904061086269440000 ≤ (81066828704598395869471627870782999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8165267006331124741418012559540224 rfl
  have hInt80 : (81066828704598395869471627870782999 : Int) * 1099511627776 < ((7662634141826 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3467014939780742162643073709899775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.lo))) = N3.frac (7662634141826) 1099511627776 := root129_rdn_cert (7662634141826 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7662634142718 : Int)-1) * 5816140973055933452030543134720000 < (40533414357011404881641336340272201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3027357119795002085513306598014975 rfl
  have hInt84 : (40533414357011404881641336340272201 : Int) * 1099511627776 ≤ (7662634142718 : Int) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2788783853260931366517236536705024 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.hi))) = N3.frac (7662634142718) 1099511627776 := root129_rup_cert (7662634142718 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082F04.g.lo = N3.frac (3831317070913) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7662634141826 : Int) * 549755813888 = (3831317070913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.lo))) = q11EdgeS003G038082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082F04.g.hi = N3.frac (3831317071359) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7662634142718 : Int) * 549755813888 = (3831317071359 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F04AtanValue.hi))) = q11EdgeS003G038082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082F04.l.lo = N3.frac (4210953174931) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4210953174931 : Int) * 2199023255552 = (4210953174931 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.lo) = q11EdgeS003G038082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082F04.l.hi = N3.frac (2105476587597) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2105476587597 : Int) * 1099511627776 = (2105476587597 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F04LogValue.hi) = q11EdgeS003G038082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082F04.a.lo = N3.frac (410650828747) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (410650828747 : Int) * 274877906944 = (410650828747 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G038082F04AtanValue.lo = q11EdgeS003G038082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082F04.a.hi = N3.frac (821301657495) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (821301657495 : Int) * 549755813888 = (821301657495 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G038082F04AtanValue.hi = q11EdgeS003G038082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082F04_exact : edge (q11EdgeS003G038082X + frequencyEdge 4) q11EdgeS003G038082Y = q11EdgeS003G038082F04 := by
  rw [q11EdgeS003G038082F04U_exact]
  exact q11EdgeS003G038082F04AtU_exact

end Li2Lean.P0.Q11Data
end
