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
def q11EdgeS003G038082P06U : Rat := ((6698730240397411165281 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082P06LogArgument : Rat := ((52470360969990762624643381229170002299808961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082P06AtanArgument : Rat := ((6698730240397411165281 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082P06U_exact : q11EdgeS003G038082X - pinnedEdge 6 = q11EdgeS003G038082P06U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (32 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (6698730240397411165281 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 6) = N3.frac (6698730240397411165281) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P06U = N3.frac (6698730240397411165281) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6698730240397411165281 : Int) * 5289749399758814845000 = (6698730240397411165281 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 6) = q11EdgeS003G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P06LogArgument_exact : q11EdgeS003G038082P06U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P06LogArgument := by
  have hBridge1 : q11EdgeS003G038082P06U = N3.frac (6698730240397411165281) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6698730240397411165281 : Int) * (6698730240397411165281 : Int) * (27981448712248741942157856278992374025000000 : Int) = (44872986833614757981320881229170002299808961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082P06U * q11EdgeS003G038082P06U) = N3.frac (44872986833614757981320881229170002299808961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06U ^ 2) = (q11EdgeS003G038082P06U * q11EdgeS003G038082P06U) := pow_two q11EdgeS003G038082P06U
  have hBridge8 : (q11EdgeS003G038082P06U ^ 2) = N3.frac (44872986833614757981320881229170002299808961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((44872986833614757981320881229170002299808961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P06U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P06LogArgument = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 = (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P06U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P06AtanArgument_exact : q11EdgeS003G038082P06U / q11EdgeS003G038082Y = q11EdgeS003G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P06U = N3.frac (6698730240397411165281) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6698730240397411165281 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (6698730240397411165281 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P06U / q11EdgeS003G038082Y) = N3.frac (6698730240397411165281) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P06AtanArgument = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6698730240397411165281 : Int) * 2756333458850000000000 = (6698730240397411165281 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P06U / q11EdgeS003G038082Y) = q11EdgeS003G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P06LogK : Int := 1
def q11EdgeS003G038082P06LogDown : Rat := ((1030893228463 : Rat) / 1099511627776)
def q11EdgeS003G038082P06LogUp : Rat := ((64430826779 : Rat) / 68719476736)
def q11EdgeS003G038082P06LogY : Rat := ((-68618399313 : Rat) / 2130404856239)
theorem q11EdgeS003G038082P06LogK_exact : logRed q11EdgeS003G038082P06LogArgument = q11EdgeS003G038082P06LogK := by
  have hBridge1 : q11EdgeS003G038082P06LogArgument = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7726491539306305594754091765969805170296641 : Int) * 52470360969990762624643381229170002299808961 + (-14488592219369771167392163140007652308951440 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P06LogArgument.num = (52470360969990762624643381229170002299808961 : Int) ∧ q11EdgeS003G038082P06LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (7726491539306305594754091765969805170296641) (-14488592219369771167392163140007652308951440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 52470360969990762624643381229170002299808961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (52470360969990762624643381229170002299808961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 52470360969990762624643381229170002299808961 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55962897424497483884315712557984748050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52470360969990762624643381229170002299808961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P06LogArgument / pow2z (1 : Int)) = N3.frac (52470360969990762624643381229170002299808961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (55962897424497483884315712557984748050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55962897424497483884315712557984748049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (52470360969990762624643381229170002299808961 : Int) * 3 ≤ (4 : Int) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66440506788017647663332706544428985300573117 rfl
  have hBridge42 : (q11EdgeS003G038082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55962897424497483884315712557984748050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55962897424497483884315712557984748049999999 rfl
  have hInt45 : (2 : Int) * 55962897424497483884315712557984748050000000 ≤ (52470360969990762624643381229170002299808961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45485288060977320105298718571540510799426883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 52470360969990762624643381229170002299808961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G038082P06LogDown_exact : rdn (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK) = q11EdgeS003G038082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogArgument = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55962897424497483884315712557984748050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52470360969990762624643381229170002299808961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK) = N3.frac (52470360969990762624643381229170002299808961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55962897424497483884315712557984748050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1030893228463 : Int) * 55962897424497483884315712557984748050000000 ≤ (52470360969990762624643381229170002299808961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24922754182727658330023915714470535791300736 rfl
  have hInt18 : (52470360969990762624643381229170002299808961 : Int) * 1099511627776 < ((1030893228463 : Int)+1) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31040143241769825554291796843514212258699263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK)) = N3.frac (1030893228463) 1099511627776 := root129_rdn_cert (1030893228463 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P06LogDown = N3.frac (1030893228463) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030893228463 : Int) * 1099511627776 = (1030893228463 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK)) = q11EdgeS003G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P06LogUp_exact : rup (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK) = q11EdgeS003G038082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogArgument = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55962897424497483884315712557984748050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52470360969990762624643381229170002299808961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (52470360969990762624643381229170002299808961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK) = N3.frac (52470360969990762624643381229170002299808961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55962897424497483884315712557984748050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1030893228464 : Int)-1) * 55962897424497483884315712557984748050000000 < (52470360969990762624643381229170002299808961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24922754182727658330023915714470535791300735 rfl
  have hInt18 : (52470360969990762624643381229170002299808961 : Int) * 1099511627776 ≤ (1030893228464 : Int) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31040143241769825554291796843514212258699264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK)) = N3.frac (1030893228464) 1099511627776 := root129_rup_cert (1030893228464 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P06LogUp = N3.frac (64430826779) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030893228464 : Int) * 68719476736 = (64430826779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P06LogArgument / pow2z q11EdgeS003G038082P06LogK)) = q11EdgeS003G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P06LogY_exact : logCoordinate q11EdgeS003G038082P06LogDown = q11EdgeS003G038082P06LogY := by
  have hBridge1 : q11EdgeS003G038082P06LogDown = N3.frac (1030893228463) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1030893228463 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-68618399313 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P06LogDown - (1 : Rat)) = N3.frac (-68618399313) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1030893228463 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2130404856239 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P06LogDown + (1 : Rat)) = N3.frac (2130404856239) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68618399313 : Int) * 1099511627776 * (2130404856239 : Int) = (-68618399313 : Int) * 1099511627776 * (2130404856239 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P06LogDown - (1 : Rat)) / (q11EdgeS003G038082P06LogDown + (1 : Rat))) = N3.frac (-68618399313) (2130404856239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P06LogDown = ((q11EdgeS003G038082P06LogDown - (1 : Rat)) / (q11EdgeS003G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P06LogDown = N3.frac (-68618399313) (2130404856239) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt23 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68618399313 : Int) * 2130404856239 = (-68618399313 : Int) * 2130404856239 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P06LogDown = q11EdgeS003G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P06LogH0 : Rat := ((741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332 : Rat) / 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385)
def q11EdgeS003G038082P06LogH1 : Rat := ((163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489 : Rat) / 490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555)
def q11EdgeS003G038082P06LogH2 : Rat := ((7204196436562870979783563554686238839591044355168298283805314747068669311072 : Rat) / 35994288222194453097397213107834771413963269496358611062296507374708621925985)
def q11EdgeS003G038082P06LogH3 : Rat := ((226773258770576141567710380102225379005805942787575 : Rat) / 1586131896775025526664643421850961030215417256777357)
def q11EdgeS003G038082P06LogH4 : Rat := ((49967249728872361699324052 : Rat) / 449323860297184711465286979)
def q11EdgeS003G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P06LogP1 : Rat := ((4708484724278318871969 : Rat) / 4538624851486714257225121)
def q11EdgeS003G038082P06LogP2 : Rat := ((22169828398762276490211357997606096613936961 : Rat) / 20599115542532799047592771712350143249550873464641)
def q11EdgeS003G038082P06LogP3 : Rat := ((104386298355443840993314332971569648104275661779471929469595946209 : Rat) / 93491657719985592460771982098272133542761738951580807954016902271970446561)
def q11EdgeS003G038082P06LogP4 : Rat := ((491501291230566324364212132562473060024324440781334518166681529827880083547104081915521 : Rat) / 424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881)
def q11EdgeS003G038082P06LogP5 : Rat := ((2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849 : Rat) / 1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601)
def q11EdgeS003G038082P06LogP6 : Rat := ((10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681 : Rat) / 8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721)
theorem q11EdgeS003G038082P06LogH6_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 6 0 = q11EdgeS003G038082P06LogH6 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P06LogH5_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 5 1 = q11EdgeS003G038082P06LogH5 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4538624851486714257225121 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH6)) = q11EdgeS003G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 5 0 q11EdgeS003G038082P06LogH6 q11EdgeS003G038082P06LogH5 q11EdgeS003G038082P06LogH6_exact hBridge32
theorem q11EdgeS003G038082P06LogH4_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 4 2 = q11EdgeS003G038082P06LogH4 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH4 = N3.frac (49967249728872361699324052) (449323860297184711465286979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49924873366353856829476331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (1 : Int) * (49924873366353856829476331 : Int) = (4708484724278318871969 : Int) * 4538624851486714257225121 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH5) = N3.frac (4708484724278318871969) (49924873366353856829476331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49924873366353856829476331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449323860297184711465286979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49924873366353856829476331 + (4708484724278318871969 : Int) * 9) * (449323860297184711465286979 : Int) = (49967249728872361699324052 : Int) * 9 * 49924873366353856829476331 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH5)) = N3.frac (49967249728872361699324052) (449323860297184711465286979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449323860297184711465286979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449323860297184711465286979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49967249728872361699324052 : Int) * 449323860297184711465286979 = (49967249728872361699324052 : Int) * 449323860297184711465286979 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH5)) = q11EdgeS003G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 4 1 q11EdgeS003G038082P06LogH5 q11EdgeS003G038082P06LogH4 q11EdgeS003G038082P06LogH5_exact hBridge32
theorem q11EdgeS003G038082P06LogH3_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 3 3 = q11EdgeS003G038082P06LogH3 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH3 = N3.frac (226773258770576141567710380102225379005805942787575) (1586131896775025526664643421850961030215417256777357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH4 = N3.frac (49967249728872361699324052) (449323860297184711465286979) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449323860297184711465286979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226590270967860789523520488835851575745059608111051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (49967249728872361699324052 : Int) * (226590270967860789523520488835851575745059608111051 : Int) = (26141114673621720598555895196257608678047810932 : Int) * 4538624851486714257225121 * 449323860297184711465286979 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH4) = N3.frac (26141114673621720598555895196257608678047810932) (226590270967860789523520488835851575745059608111051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226590270967860789523520488835851575745059608111051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1586131896775025526664643421850961030215417256777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226590270967860789523520488835851575745059608111051 + (26141114673621720598555895196257608678047810932 : Int) * 7) * (1586131896775025526664643421850961030215417256777357 : Int) = (226773258770576141567710380102225379005805942787575 : Int) * 7 * 226590270967860789523520488835851575745059608111051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH4)) = N3.frac (226773258770576141567710380102225379005805942787575) (1586131896775025526664643421850961030215417256777357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1586131896775025526664643421850961030215417256777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1586131896775025526664643421850961030215417256777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226773258770576141567710380102225379005805942787575 : Int) * 1586131896775025526664643421850961030215417256777357 = (226773258770576141567710380102225379005805942787575 : Int) * 1586131896775025526664643421850961030215417256777357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH4)) = q11EdgeS003G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 3 2 q11EdgeS003G038082P06LogH4 q11EdgeS003G038082P06LogH3 q11EdgeS003G038082P06LogH4_exact hBridge32
theorem q11EdgeS003G038082P06LogH2_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 2 4 = q11EdgeS003G038082P06LogH2 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH2 = N3.frac (7204196436562870979783563554686238839591044355168298283805314747068669311072) (35994288222194453097397213107834771413963269496358611062296507374708621925985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH3 = N3.frac (226773258770576141567710380102225379005805942787575) (1586131896775025526664643421850961030215417256777357) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1586131896775025526664643421850961030215417256777357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7198857644438890619479442621566954282792653899271722212459301474941724385197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (226773258770576141567710380102225379005805942787575 : Int) * (7198857644438890619479442621566954282792653899271722212459301474941724385197 : Int) = (1067758424796072060824186623856911359678091179315214269202654425388985175 : Int) * 4538624851486714257225121 * 1586131896775025526664643421850961030215417256777357 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH3) = N3.frac (1067758424796072060824186623856911359678091179315214269202654425388985175) (7198857644438890619479442621566954282792653899271722212459301474941724385197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7198857644438890619479442621566954282792653899271722212459301474941724385197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35994288222194453097397213107834771413963269496358611062296507374708621925985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7198857644438890619479442621566954282792653899271722212459301474941724385197 + (1067758424796072060824186623856911359678091179315214269202654425388985175 : Int) * 5) * (35994288222194453097397213107834771413963269496358611062296507374708621925985 : Int) = (7204196436562870979783563554686238839591044355168298283805314747068669311072 : Int) * 5 * 7198857644438890619479442621566954282792653899271722212459301474941724385197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH3)) = N3.frac (7204196436562870979783563554686238839591044355168298283805314747068669311072) (35994288222194453097397213107834771413963269496358611062296507374708621925985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35994288222194453097397213107834771413963269496358611062296507374708621925985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35994288222194453097397213107834771413963269496358611062296507374708621925985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7204196436562870979783563554686238839591044355168298283805314747068669311072 : Int) * 35994288222194453097397213107834771413963269496358611062296507374708621925985 = (7204196436562870979783563554686238839591044355168298283805314747068669311072 : Int) * 35994288222194453097397213107834771413963269496358611062296507374708621925985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH3)) = q11EdgeS003G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 2 3 q11EdgeS003G038082P06LogH3 q11EdgeS003G038082P06LogH2 q11EdgeS003G038082P06LogH3_exact hBridge32
theorem q11EdgeS003G038082P06LogH1_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 1 5 = q11EdgeS003G038082P06LogH1 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH1 = N3.frac (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489) (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH2 = N3.frac (7204196436562870979783563554686238839591044355168298283805314747068669311072) (35994288222194453097397213107834771413963269496358611062296507374708621925985) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35994288222194453097397213107834771413963269496358611062296507374708621925985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (7204196436562870979783563554686238839591044355168298283805314747068669311072 : Int) * (163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185 : Int) = (33920848872256576899561089542164741401537212591078657920577826850082767051401268656167447402140768 : Int) * 4538624851486714257225121 * 35994288222194453097397213107834771413963269496358611062296507374708621925985 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH2) = N3.frac (33920848872256576899561089542164741401537212591078657920577826850082767051401268656167447402140768) (163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185 + (33920848872256576899561089542164741401537212591078657920577826850082767051401268656167447402140768 : Int) * 3) * (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 : Int) = (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489 : Int) * 3 * 163364571036827287838613209137051507028707722996944289888876208282384692538770583202136477944744669185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH2)) = N3.frac (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489) (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489 : Int) * 490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 = (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489 : Int) * 490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH2)) = q11EdgeS003G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 1 4 q11EdgeS003G038082P06LogH2 q11EdgeS003G038082P06LogH1 q11EdgeS003G038082P06LogH2_exact hBridge32
theorem q11EdgeS003G038082P06LogH0_exact : hsum (q11EdgeS003G038082P06LogY ^ 2) 0 6 = q11EdgeS003G038082P06LogH0 := by
  have hBridge1 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt2 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge6 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge8 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P06LogH0 = N3.frac (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332) (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P06LogH1 = N3.frac (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489) (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555) := rfl
  have hInt19 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4708484724278318871969 : Int) * (163466333583444057569311892405678001252912334634717525862637941762934940839924787008104980286951091489 : Int) * (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) = (256559578203810096647178009406791220562691862392697573410295500865541591314916518961973193329442905128292707916497265523947 : Int) * 4538624851486714257225121 * 490093713110481863515839627411154521086123168990832869666628624847154077616311749606409433834234007555 := rfl
  have hBridge23 : ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH1) = N3.frac (256559578203810096647178009406791220562691862392697573410295500865541591314916518961973193329442905128292707916497265523947) (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 + (256559578203810096647178009406791220562691862392697573410295500865541591314916518961973193329442905128292707916497265523947 : Int) * 1) * (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) = (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332 : Int) * 1 * 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH1)) = N3.frac (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332) (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332 : Int) * 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 = (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332 : Int) * 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P06LogY ^ 2) * q11EdgeS003G038082P06LogH1)) = q11EdgeS003G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 0 5 q11EdgeS003G038082P06LogH1 q11EdgeS003G038082P06LogH0 q11EdgeS003G038082P06LogH1_exact hBridge32
theorem q11EdgeS003G038082P06LogP0_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P06LogP0 := by
  have hBridge1 : q11EdgeS003G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P06LogP1_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P06LogP1 := by
  have hBridge1 : q11EdgeS003G038082P06LogP1 = N3.frac (4708484724278318871969) (4538624851486714257225121) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4708484724278318871969 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 1 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP0 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4708484724278318871969 : Int) * 4538624851486714257225121 = (4708484724278318871969 : Int) * 4538624851486714257225121 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP0 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 0 q11EdgeS003G038082P06LogP0 q11EdgeS003G038082P06LogP1 q11EdgeS003G038082P06LogP0_exact hBridge19
theorem q11EdgeS003G038082P06LogP2_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P06LogP2 := by
  have hBridge1 : q11EdgeS003G038082P06LogP2 = N3.frac (22169828398762276490211357997606096613936961) (20599115542532799047592771712350143249550873464641) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP1 = N3.frac (4708484724278318871969) (4538624851486714257225121) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20599115542532799047592771712350143249550873464641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4708484724278318871969 : Int) * (4708484724278318871969 : Int) * (20599115542532799047592771712350143249550873464641 : Int) = (22169828398762276490211357997606096613936961 : Int) * 4538624851486714257225121 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP1 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (22169828398762276490211357997606096613936961) (20599115542532799047592771712350143249550873464641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20599115542532799047592771712350143249550873464641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20599115542532799047592771712350143249550873464641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22169828398762276490211357997606096613936961 : Int) * 20599115542532799047592771712350143249550873464641 = (22169828398762276490211357997606096613936961 : Int) * 20599115542532799047592771712350143249550873464641 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP1 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 1 q11EdgeS003G038082P06LogP1 q11EdgeS003G038082P06LogP2 q11EdgeS003G038082P06LogP1_exact hBridge19
theorem q11EdgeS003G038082P06LogP3_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P06LogP3 := by
  have hBridge1 : q11EdgeS003G038082P06LogP3 = N3.frac (104386298355443840993314332971569648104275661779471929469595946209) (93491657719985592460771982098272133542761738951580807954016902271970446561) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP2 = N3.frac (22169828398762276490211357997606096613936961) (20599115542532799047592771712350143249550873464641) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (20599115542532799047592771712350143249550873464641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93491657719985592460771982098272133542761738951580807954016902271970446561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22169828398762276490211357997606096613936961 : Int) * (4708484724278318871969 : Int) * (93491657719985592460771982098272133542761738951580807954016902271970446561 : Int) = (104386298355443840993314332971569648104275661779471929469595946209 : Int) * 20599115542532799047592771712350143249550873464641 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP2 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (104386298355443840993314332971569648104275661779471929469595946209) (93491657719985592460771982098272133542761738951580807954016902271970446561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93491657719985592460771982098272133542761738951580807954016902271970446561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93491657719985592460771982098272133542761738951580807954016902271970446561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (104386298355443840993314332971569648104275661779471929469595946209 : Int) * 93491657719985592460771982098272133542761738951580807954016902271970446561 = (104386298355443840993314332971569648104275661779471929469595946209 : Int) * 93491657719985592460771982098272133542761738951580807954016902271970446561 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP2 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 2 q11EdgeS003G038082P06LogP2 q11EdgeS003G038082P06LogP3 q11EdgeS003G038082P06LogP2_exact hBridge19
theorem q11EdgeS003G038082P06LogP4_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P06LogP4 := by
  have hBridge1 : q11EdgeS003G038082P06LogP4 = N3.frac (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521) (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP3 = N3.frac (104386298355443840993314332971569648104275661779471929469595946209) (93491657719985592460771982098272133542761738951580807954016902271970446561) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (93491657719985592460771982098272133542761738951580807954016902271970446561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (104386298355443840993314332971569648104275661779471929469595946209 : Int) * (4708484724278318871969 : Int) * (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 : Int) = (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521 : Int) * 93491657719985592460771982098272133542761738951580807954016902271970446561 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP3 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521) (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521 : Int) * 424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 = (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521 : Int) * 424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP3 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 3 q11EdgeS003G038082P06LogP3 q11EdgeS003G038082P06LogP4 q11EdgeS003G038082P06LogP3_exact hBridge19
theorem q11EdgeS003G038082P06LogP5_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P06LogP5 := by
  have hBridge1 : q11EdgeS003G038082P06LogP5 = N3.frac (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849) (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP4 = N3.frac (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521) (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (491501291230566324364212132562473060024324440781334518166681529827880083547104081915521 : Int) * (4708484724278318871969 : Int) * (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 : Int) = (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849 : Int) * 424323561134616332048345997758575342931708371420634519191886255278921279321482034291263579077258881 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP4 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849) (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849 : Int) * 1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 = (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849 : Int) * 1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP4 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 4 q11EdgeS003G038082P06LogP4 q11EdgeS003G038082P06LogP5 q11EdgeS003G038082P06LogP4_exact hBridge19
theorem q11EdgeS003G038082P06LogP6_exact : (q11EdgeS003G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P06LogP6 := by
  have hBridge1 : q11EdgeS003G038082P06LogP6 = N3.frac (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681) (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721) := rfl
  have hBridge2 : q11EdgeS003G038082P06LogP5 = N3.frac (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849) (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601) := rfl
  have hBridge3 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hInt4 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge8 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge10 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge9.trans hBridge8
  have hInt11 : (1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2314226321722190785084320009755953460634278093325677809181258233054116663987146115716706771356567177472930849 : Int) * (4708484724278318871969 : Int) * (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 : Int) = (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681 : Int) * 1925845459636911767865843888312622323450743173189364884505534680533857877562779902885453681972303037790484081048018013549601 * 4538624851486714257225121 := rfl
  have hBridge15 : (q11EdgeS003G038082P06LogP5 * (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681) (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681 : Int) * 8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 = (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681 : Int) * 8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 := rfl
  have hBridge19 : (q11EdgeS003G038082P06LogP5 * (q11EdgeS003G038082P06LogY ^ 2)) = q11EdgeS003G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06LogY ^ 2) 5 q11EdgeS003G038082P06LogP5 q11EdgeS003G038082P06LogP6 q11EdgeS003G038082P06LogP5_exact hBridge19
def q11EdgeS003G038082P06LogPositive : QI := ⟨((691270340987 : Rat) / 1099511627776), ((691270340989 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P06LogPositive_exact : logPos q11EdgeS003G038082P06LogArgument q11EdgeS003G038082P06LogK = q11EdgeS003G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P06LogArgument q11EdgeS003G038082P06LogK q11EdgeS003G038082P06LogDown q11EdgeS003G038082P06LogUp q11EdgeS003G038082P06LogY q11EdgeS003G038082P06LogH0 q11EdgeS003G038082P06LogP6 q11EdgeS003G038082P06LogPositive
    q11EdgeS003G038082P06LogDown_exact q11EdgeS003G038082P06LogUp_exact q11EdgeS003G038082P06LogY_exact q11EdgeS003G038082P06LogH0_exact q11EdgeS003G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06LogDown = N3.frac (1030893228463) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P06LogUp = N3.frac (64430826779) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G038082P06LogY = N3.frac (-68618399313) (2130404856239) := rfl
  have hBridge7 : q11EdgeS003G038082P06LogH0 = N3.frac (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332) (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385) := rfl
  have hBridge8 : q11EdgeS003G038082P06LogP6 = N3.frac (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681) (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1030893228463 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030893228462 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2130404856239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130404856238 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68618399313 : Int) * 1 < (0 : Int) * 2130404856239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68618399312 rfl
  have hBridge16 : q11EdgeS003G038082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082P06LogY) = N3.frac (68618399313) (2130404856239) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68618399313) (2130404856239))
  have hInt18 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68618399313 : Int) * (741707061538414840724997075009766385749098813540298178108041147506400824452985179129861640752666112454464663911403432482120332 : Int) * (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) = (-50894751321914813629913143713777163232176455017402711602503962315828945995747351816403679947607797173763818837921021184296967674092131916 : Int) * 2130404856239 * 741450501960211030628349897000359594528536121677905480534630852005535282861670262610899667559336669549336371203486935216596385 := rfl
  have hBridge22 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0) = N3.frac (-50894751321914813629913143713777163232176455017402711602503962315828945995747351816403679947607797173763818837921021184296967674092131916) (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-50894751321914813629913143713777163232176455017402711602503962315828945995747351816403679947607797173763818837921021184296967674092131916 : Int) * (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) = (-101789502643829627259826287427554326464352910034805423205007924631657891991494703632807359895215594347527637675842042368593935348184263832 : Int) * 1 * 1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) = N3.frac (-101789502643829627259826287427554326464352910034805423205007924631657891991494703632807359895215594347527637675842042368593935348184263832) (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18621208557587170020875167232753347334224669569032020924552925550862251290248634159969393748042608702771198572941112435087398090457712213626326541800035214862319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68618399313 : Int) * (10896499284351737542725776038563512293116125795337594447664792093028203200577034277860678057361611082782595602739287017926021471681 : Int) * (18621208557587170020875167232753347334224669569032020924552925550862251290248634159969393748042608702771198572941112435087398090457712213626326541800035214862319 : Int) = (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 2130404856239 * 8740690063230941628947813562172438032062698640116616383437803352068878446597087652917314697951181580465223167520757893939919255331471846589756726721 := rfl
  have hBridge32 : ((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) = N3.frac (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153) (18621208557587170020875167232753347334224669569032020924552925550862251290248634159969393748042608702771198572941112435087398090457712213626326541800035214862319) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2130404856239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68618399313 : Int) * (-68618399313 : Int) * (4538624851486714257225121 : Int) = (4708484724278318871969 : Int) * 2130404856239 * 2130404856239 := rfl
  have hBridge37 : (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) = N3.frac (4708484724278318871969) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082P06LogY ^ 2) = (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogY) := pow_two q11EdgeS003G038082P06LogY
  have hBridge39 : (q11EdgeS003G038082P06LogY ^ 2) = N3.frac (4708484724278318871969) (4538624851486714257225121) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4538624851486714257225121 - (4708484724278318871969 : Int) * 1) * (4538624851486714257225121 : Int) = (4533916366762435938353152 : Int) * 1 * 4538624851486714257225121 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2)) = N3.frac (4533916366762435938353152) (4538624851486714257225121) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18621208557587170020875167232753347334224669569032020924552925550862251290248634159969393748042608702771198572941112435087398090457712213626326541800035214862319 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4538624851486714257225121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18601890442759442106468442576017403340209052296711262386873774212998202292786469821091806814988386871618850683594667475866493836572009051984817551950150660784128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4533916366762435938353152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 4538624851486714257225121 * (18601890442759442106468442576017403340209052296711262386873774212998202292786469821091806814988386871618850683594667475866493836572009051984817551950150660784128 : Int) = (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 18621208557587170020875167232753347334224669569032020924552925550862251290248634159969393748042608702771198572941112435087398090457712213626326541800035214862319 * (4533916366762435938353152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))) = N3.frac (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153) (18601890442759442106468442576017403340209052296711262386873774212998202292786469821091806814988386871618850683594667475866493836572009051984817551950150660784128) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18601890442759442106468442576017403340209052296711262386873774212998202292786469821091806814988386871618850683594667475866493836572009051984817551950150660784128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * (9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 : Int) = (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 1 * 18601890442759442106468442576017403340209052296711262386873774212998202292786469821091806814988386871618850683594667475866493836572009051984817551950150660784128 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2)))) = N3.frac (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153) (9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G038082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G038082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((64430826779 : Int) * 1099511627776 - (1030893228463 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1030893228463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1030893228463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1030893228463 : Int) = (1 : Int) * 1099511627776 * (1030893228463 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) / q11EdgeS003G038082P06LogDown) = N3.frac (1) (1030893228463) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-101789502643829627259826287427554326464352910034805423205007924631657891991494703632807359895215594347527637675842042368593935348184263832 : Int) * 9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 - (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015) * (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) = (-32964649428676242249106020580733383234208883956097191819223838936904885630001042387169539111849894419755587145233570219285769839881510795909102014023630261447591 : Int) * 1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 * 9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) = N3.frac (-32964649428676242249106020580733383234208883956097191819223838936904885630001042387169539111849894419755587145233570219285769839881510795909102014023630261447591) (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-32964649428676242249106020580733383234208883956097191819223838936904885630001042387169539111849894419755587145233570219285769839881510795909102014023630261447591 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520) * (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Int) = (30671707934582281889052591351867081335426702440474301388320420157883764678639753445939026904397028362901343000131117390259449820009600406326344777152872362312885057970841209609 : Int) * 511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogK : Rat) * L2.lo)) = N3.frac (30671707934582281889052591351867081335426702440474301388320420157883764678639753445939026904397028362901343000131117390259449820009600406326344777152872362312885057970841209609) (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-101789502643829627259826287427554326464352910034805423205007924631657891991494703632807359895215594347527637675842042368593935348184263832 : Int) * 9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 + (747700339007466259052130698671958373440826620904014769450714384210534290588099570095532602320976148515382444235362313228964730437218779355153 : Int) * 1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015) * (73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360 : Int) = (-4709235632668034595265569041416013534067786728883110105818987233923322998631780017715823878165563101321000127132313411799100139141665191531854523704223504625823 : Int) * 1579589750036877768403891788156841539312870327286336836721010453127786479117158836340995083061201529493455000811618523635627727912812096015 * 9300945221379721053234221288008701670104526148355631193436887106499101146393234910545903407494193435809425341797333737933246918286004525992408775975075330392064 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) = N3.frac (-4709235632668034595265569041416013534067786728883110105818987233923322998631780017715823878165563101321000127132313411799100139141665191531854523704223504625823) (73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1030893228463 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4709235632668034595265569041416013534067786728883110105818987233923322998631780017715823878165563101321000127132313411799100139141665191531854523704223504625823 : Int) * 1030893228463 + (1 : Int) * 73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360) * (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) = (-32964649428180020081921459738150234909500310473701545726418222041981161295080161877670803963285333284225219741719414002399246664261438348544416963445257374405721 : Int) * 73078855310840665418268881548639798836535562594222816519861255836778651864518274297146383916025805567074056256979050798046940072247178418511783239804163310223360 * 1030893228463 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) / q11EdgeS003G038082P06LogDown)) = N3.frac (-32964649428180020081921459738150234909500310473701545726418222041981161295080161877670803963285333284225219741719414002399246664261438348544416963445257374405721) (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32964649428180020081921459738150234909500310473701545726418222041981161295080161877670803963285333284225219741719414002399246664261438348544416963445257374405721 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520) * (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Int) = (30671707934629605322708913147307662941589389327570336838746652098447279774403904952396945616213452642649343344495887979692742358597068153342394508510838130742779742064185816311 : Int) * 511551987175884657927882170840478591855748938159559715639028790857450563051627920080024687412180638969518393798853355586328580505730248929582482678629143171563520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) / q11EdgeS003G038082P06LogDown)) + ((q11EdgeS003G038082P06LogK : Rat) * L2.hi)) = N3.frac (30671707934629605322708913147307662941589389327570336838746652098447279774403904952396945616213452642649343344495887979692742358597068153342394508510838130742779742064185816311) (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (691270340987 : Int) * 48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 ≤ (30671707934582281889052591351867081335426702440474301388320420157883764678639753445939026904397028362901343000131117390259449820009600406326344777152872362312885057970841209609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33614533630411372068003397688918649673114768283174285316562880822399913685347331512398165543556120580444435281528580013250126932204606595372338518317347684307741921212402499584 rfl
  have hInt115 : (30671707934582281889052591351867081335426702440474301388320420157883764678639753445939026904397028362901343000131117390259449820009600406326344777152872362312885057970841209609 : Int) * 1099511627776 < ((691270340987 : Int)+1) * 48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15170865537210684695443617199890420137347128437669956363489761127964252865444210548456239612787400439445243082162116282137959434995314910515883477859290267692258078787597500415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogK : Rat) * L2.lo))) = N3.frac (691270340987) 1099511627776 := root129_rdn_cert (691270340987 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((691270340989 : Int)-1) * 48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 < (30671707934629605322708913147307662941589389327570336838746652098447279774403904952396945616213452642649343344495887979692742358597068153342394508510838130742779742064185816311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36861800034201235962297159680209992167425139296677677615624004532026492587584568325909465904784849274072216414448348187363994840520892012248569512580885580030365164238941454335 rfl
  have hInt119 : (30671707934629605322708913147307662941589389327570336838746652098447279774403904952396945616213452642649343344495887979692742358597068153342394508510838130742779742064185816311 : Int) * 1099511627776 ≤ (691270340989 : Int) * 48785399167622056763447014888809069810461896720844241680052641950364166550791542060854405156343521019889678363690696295388086367199921505888221996176637952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11923599133420820801149855208599077643036757424166564064428637418337673963206973734944939251558671745817461949242348108024091526679029493639652483595752371969634835761058545664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) / q11EdgeS003G038082P06LogDown)) + ((q11EdgeS003G038082P06LogK : Rat) * L2.hi))) = N3.frac (691270340989) 1099511627776 := root129_rup_cert (691270340989 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082P06LogPositive.lo = N3.frac (691270340987) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082P06LogPositive.hi = N3.frac (691270340989) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (691270340987 : Int) * 1099511627776 = (691270340987 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogK : Rat) * L2.lo))) = q11EdgeS003G038082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (691270340989 : Int) * 1099511627776 = (691270340989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082P06LogY * q11EdgeS003G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P06LogY) * q11EdgeS003G038082P06LogP6) / ((1 : Rat) - (q11EdgeS003G038082P06LogY ^ 2))))) + ((q11EdgeS003G038082P06LogUp - q11EdgeS003G038082P06LogDown) / q11EdgeS003G038082P06LogDown)) + ((q11EdgeS003G038082P06LogK : Rat) * L2.hi))) = q11EdgeS003G038082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082P06LogValue : QI := ⟨((691270340987 : Rat) / 1099511627776), ((691270340989 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P06LogValue_exact : logI q11EdgeS003G038082P06LogArgument = q11EdgeS003G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P06LogArgument q11EdgeS003G038082P06LogK q11EdgeS003G038082P06LogPositive q11EdgeS003G038082P06LogValue q11EdgeS003G038082P06LogK_exact q11EdgeS003G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06LogArgument = N3.frac (52470360969990762624643381229170002299808961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (52470360969990762624643381229170002299808961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52470360969990762624643381229170002299808960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P06LogPositive.lo = N3.frac (691270340987) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P06LogPositive.hi = N3.frac (691270340989) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P06LogValue.lo = N3.frac (691270340987) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P06LogValue.hi = N3.frac (691270340989) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (691270340987 : Int) * 1099511627776 = (691270340987 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P06LogPositive.lo = q11EdgeS003G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (691270340989 : Int) * 1099511627776 = (691270340989 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P06LogPositive.hi = q11EdgeS003G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P06AtanMagnitude : Rat := ((6698730240397411165281 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082P06AtanReduced : Rat := ((2756333458850000000000 : Rat) / 6698730240397411165281)
def q11EdgeS003G038082P06AtanRatio : Rat := ((-1186063322697411165281 : Rat) / 16153793939644822330562)
def q11EdgeS003G038082P06AtanDown : Rat := ((-80729667561 : Rat) / 1099511627776)
def q11EdgeS003G038082P06AtanUp : Rat := ((-10091208445 : Rat) / 137438953472)
def q11EdgeS003G038082P06AtanIndex : Nat := 2
theorem q11EdgeS003G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P06AtanArgument = q11EdgeS003G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P06AtanArgument = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (6698730240397411165281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6698730240397411165281 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P06AtanMagnitude = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6698730240397411165281 : Int) * 2756333458850000000000 = (6698730240397411165281 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P06AtanArgument = q11EdgeS003G038082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P06AtanMagnitude = q11EdgeS003G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P06AtanMagnitude = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (6698730240397411165281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3942396781547411165280 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (6698730240397411165281 : Int) = (2756333458850000000000 : Int) * 1 * (6698730240397411165281 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P06AtanMagnitude) = N3.frac (2756333458850000000000) (6698730240397411165281) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P06AtanReduced = N3.frac (2756333458850000000000) (6698730240397411165281) := rfl
  have hInt14 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 6698730240397411165281 = (2756333458850000000000 : Int) * 6698730240397411165281 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P06AtanMagnitude) = q11EdgeS003G038082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P06AtanIndex_exact : atIdx q11EdgeS003G038082P06AtanReduced = q11EdgeS003G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P06AtanReduced = N3.frac (2756333458850000000000) (6698730240397411165281) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6698730240397411165281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6698730240397411165280 rfl
  have hInt12 : (1 : Int) * 6698730240397411165281 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15351937430402588834719 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6698730240397411165281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6698730240397411165280 rfl
  have hInt24 : (3 : Int) * 6698730240397411165281 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1954476949607766504157 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6698730240397411165281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6698730240397411165280 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2756333458850000000000 : Int) * 8 < (5 : Int) * 6698730240397411165281 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11442983531187055826404 rfl
  have hBridge37 : q11EdgeS003G038082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G038082P06AtanIndex]
theorem q11EdgeS003G038082P06AtanRatio_exact : (q11EdgeS003G038082P06AtanReduced - (q11EdgeS003G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P06AtanReduced * ((q11EdgeS003G038082P06AtanIndex : Rat) / 4)) = q11EdgeS003G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P06AtanReduced = N3.frac (2756333458850000000000) (6698730240397411165281) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G038082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G038082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13397460480794822330562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 2 - (1 : Int) * 6698730240397411165281) * (13397460480794822330562 : Int) = (-1186063322697411165281 : Int) * 6698730240397411165281 * 2 := rfl
  have hBridge16 : (q11EdgeS003G038082P06AtanReduced - ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1186063322697411165281) (13397460480794822330562) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (6698730240397411165281 : Int) = (1378166729425000000000 : Int) * 6698730240397411165281 * 2 := rfl
  have hBridge22 : (q11EdgeS003G038082P06AtanReduced * ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1378166729425000000000) (6698730240397411165281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6698730240397411165281 + (1378166729425000000000 : Int) * 1) * (6698730240397411165281 : Int) = (8076896969822411165281 : Int) * 1 * 6698730240397411165281 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P06AtanReduced * ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8076896969822411165281) (6698730240397411165281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (13397460480794822330562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6698730240397411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16153793939644822330562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8076896969822411165281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1186063322697411165281 : Int) * 6698730240397411165281 * (16153793939644822330562 : Int) = (-1186063322697411165281 : Int) * 13397460480794822330562 * (8076896969822411165281 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P06AtanReduced - ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P06AtanReduced * ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1186063322697411165281) (16153793939644822330562) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P06AtanRatio = N3.frac (-1186063322697411165281) (16153793939644822330562) := rfl
  have hInt35 : (16153793939644822330562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16153793939644822330562 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1186063322697411165281 : Int) * 16153793939644822330562 = (-1186063322697411165281 : Int) * 16153793939644822330562 := rfl
  have hBridge38 : ((q11EdgeS003G038082P06AtanReduced - ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P06AtanReduced * ((q11EdgeS003G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P06AtanDown_exact : rdn q11EdgeS003G038082P06AtanRatio = q11EdgeS003G038082P06AtanDown := by
  have hBridge1 : q11EdgeS003G038082P06AtanRatio = N3.frac (-1186063322697411165281) (16153793939644822330562) := rfl
  have hInt2 : 0 < (16153793939644822330562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-80729667561 : Int) * 16153793939644822330562 ≤ (-1186063322697411165281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11981287721910223854226 rfl
  have hInt4 : (-1186063322697411165281 : Int) * 1099511627776 < ((-80729667561 : Int)+1) * 16153793939644822330562 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4172506217734598476335 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P06AtanRatio) = N3.frac (-80729667561) 1099511627776 := root129_rdn_cert (-80729667561 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80729667561 : Int) * 1099511627776 = (-80729667561 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P06AtanRatio) = q11EdgeS003G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P06AtanUp_exact : rup q11EdgeS003G038082P06AtanRatio = q11EdgeS003G038082P06AtanUp := by
  have hBridge1 : q11EdgeS003G038082P06AtanRatio = N3.frac (-1186063322697411165281) (16153793939644822330562) := rfl
  have hInt2 : 0 < (16153793939644822330562 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-80729667560 : Int)-1) * 16153793939644822330562 < (-1186063322697411165281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11981287721910223854225 rfl
  have hInt4 : (-1186063322697411165281 : Int) * 1099511627776 ≤ (-80729667560 : Int) * 16153793939644822330562 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4172506217734598476336 rfl
  have hBridge5 : (rup q11EdgeS003G038082P06AtanRatio) = N3.frac (-80729667560) 1099511627776 := root129_rup_cert (-80729667560 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P06AtanUp = N3.frac (-10091208445) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-80729667560 : Int) * 137438953472 = (-10091208445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P06AtanRatio) = q11EdgeS003G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P06AtanH0 : Rat := ((992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G038082P06AtanH1 : Rat := ((819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G038082P06AtanH2 : Rat := ((135525535112761153639684795884978449125158115069345793671507796597270208077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G038082P06AtanH3 : Rat := ((16009406907487433914942032346533041415359337333735 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G038082P06AtanH4 : Rat := ((13239528502740334740569447 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P06AtanP1 : Rat := ((6517279224509575688721 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P06AtanP2 : Rat := ((42474928490224136274573396247543481486615841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P06AtanP3 : Rat := ((276820969011867641384403143785007790482656061201523764121123629361 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P06AtanP4 : Rat := ((1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P06AtanP5 : Rat := ((11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P06AtanP6 : Rat := ((76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P06AtanH6_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 6 0 = q11EdgeS003G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P06AtanH5_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 5 1 = q11EdgeS003G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6517279224509575688721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH6)) = q11EdgeS003G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 5 0 q11EdgeS003G038082P06AtanH6 q11EdgeS003G038082P06AtanH5 q11EdgeS003G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_23aafc9f642e897c : q11EdgeS003G038082P06AtanH4 = N3.frac (13239528502740334740569447) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanH4_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 4 2 = q11EdgeS003G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH4 = N3.frac (13239528502740334740569447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23aafc9f642e897c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6517279224509575688721 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6517279224509575688721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH5) = N3.frac (-6517279224509575688721) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6517279224509575688721 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13239528502740334740569447 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH5)) = N3.frac (13239528502740334740569447) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13239528502740334740569447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13239528502740334740569447 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH5)) = q11EdgeS003G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 4 1 q11EdgeS003G038082P06AtanH5 q11EdgeS003G038082P06AtanH4 q11EdgeS003G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_950334ccd6de48e3 : q11EdgeS003G038082P06AtanH3 = N3.frac (16009406907487433914942032346533041415359337333735) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanH3_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 3 3 = q11EdgeS003G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH3 = N3.frac (16009406907487433914942032346533041415359337333735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_950334ccd6de48e3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH4 = N3.frac (13239528502740334740569447) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23aafc9f642e897c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6517279224509575688721 : Int) * (13239528502740334740569447 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-9587300450356883614071544763724542979417234143 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH4) = N3.frac (-9587300450356883614071544763724542979417234143) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-9587300450356883614071544763724542979417234143 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16009406907487433914942032346533041415359337333735 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH4)) = N3.frac (16009406907487433914942032346533041415359337333735) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16009406907487433914942032346533041415359337333735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16009406907487433914942032346533041415359337333735 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH4)) = q11EdgeS003G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 3 2 q11EdgeS003G038082P06AtanH4 q11EdgeS003G038082P06AtanH3 q11EdgeS003G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_881a69df6734e7d3 : q11EdgeS003G038082P06AtanH2 = N3.frac (135525535112761153639684795884978449125158115069345793671507796597270208077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanH2_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 2 4 = q11EdgeS003G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH2 = N3.frac (135525535112761153639684795884978449125158115069345793671507796597270208077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_881a69df6734e7d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH3 = N3.frac (16009406907487433914942032346533041415359337333735) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_950334ccd6de48e3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-6517279224509575688721 : Int) * (16009406907487433914942032346533041415359337333735 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-104337775034887947645822334445255318711628998015373220771176180452302935 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH3) = N3.frac (-104337775034887947645822334445255318711628998015373220771176180452302935) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-104337775034887947645822334445255318711628998015373220771176180452302935 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135525535112761153639684795884978449125158115069345793671507796597270208077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH3)) = N3.frac (135525535112761153639684795884978449125158115069345793671507796597270208077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135525535112761153639684795884978449125158115069345793671507796597270208077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135525535112761153639684795884978449125158115069345793671507796597270208077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH3)) = q11EdgeS003G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 2 3 q11EdgeS003G038082P06AtanH3 q11EdgeS003G038082P06AtanH2 q11EdgeS003G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f13a4ce6bc55fd2d : q11EdgeS003G038082P06AtanH1 = N3.frac (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanH1_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 1 5 = q11EdgeS003G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH1 = N3.frac (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f13a4ce6bc55fd2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH2 = N3.frac (135525535112761153639684795884978449125158115069345793671507796597270208077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_881a69df6734e7d3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6517279224509575688721 : Int) * (135525535112761153639684795884978449125158115069345793671507796597270208077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-883257754380941281784557035391767615911574158967643566781592495002469970899964238797372251999517 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH2) = N3.frac (-883257754380941281784557035391767615911574158967643566781592495002469970899964238797372251999517) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-883257754380941281784557035391767615911574158967643566781592495002469970899964238797372251999517 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH2)) = N3.frac (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH2)) = q11EdgeS003G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 1 4 q11EdgeS003G038082P06AtanH2 q11EdgeS003G038082P06AtanH1 q11EdgeS003G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e858be52cf1aa257 : q11EdgeS003G038082P06AtanH0 = N3.frac (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanH0_exact : hsum (-q11EdgeS003G038082P06AtanDown ^ 2) 0 6 = q11EdgeS003G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge8 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (-6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P06AtanH0 = N3.frac (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e858be52cf1aa257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P06AtanH1 = N3.frac (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f13a4ce6bc55fd2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-6517279224509575688721 : Int) * (819705235566407557876729685769102261274306518630408385729266241526547184512846719042448286714583209 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1780749300659558569742849869987944275526464612082820912760491711825672227651045298355050241609236379057186676360212428563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH1) = N3.frac (-1780749300659558569742849869987944275526464612082820912760491711825672227651045298355050241609236379057186676360212428563) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1780749300659558569742849869987944275526464612082820912760491711825672227651045298355050241609236379057186676360212428563 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH1)) = N3.frac (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P06AtanDown ^ 2)) * q11EdgeS003G038082P06AtanH1)) = q11EdgeS003G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P06AtanDown ^ 2) 0 5 q11EdgeS003G038082P06AtanH1 q11EdgeS003G038082P06AtanH0 q11EdgeS003G038082P06AtanH1_exact hBridge33
theorem q11EdgeS003G038082P06AtanP0_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ae05763b6b846f2 : q11EdgeS003G038082P06AtanP1 = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP1_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP1 = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ae05763b6b846f2
  have hBridge2 : q11EdgeS003G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP0 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6517279224509575688721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6517279224509575688721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP0 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 0 q11EdgeS003G038082P06AtanP0 q11EdgeS003G038082P06AtanP1 q11EdgeS003G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5c0593651d02928b : q11EdgeS003G038082P06AtanP2 = N3.frac (42474928490224136274573396247543481486615841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP2_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP2 = N3.frac (42474928490224136274573396247543481486615841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c0593651d02928b
  have hBridge2 : q11EdgeS003G038082P06AtanP1 = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ae05763b6b846f2
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6517279224509575688721 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (42474928490224136274573396247543481486615841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP1 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (42474928490224136274573396247543481486615841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42474928490224136274573396247543481486615841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (42474928490224136274573396247543481486615841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP1 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 1 q11EdgeS003G038082P06AtanP1 q11EdgeS003G038082P06AtanP2 q11EdgeS003G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_af3f6502538eaf60 : q11EdgeS003G038082P06AtanP3 = N3.frac (276820969011867641384403143785007790482656061201523764121123629361) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP3_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP3 = N3.frac (276820969011867641384403143785007790482656061201523764121123629361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af3f6502538eaf60
  have hBridge2 : q11EdgeS003G038082P06AtanP2 = N3.frac (42474928490224136274573396247543481486615841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5c0593651d02928b
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42474928490224136274573396247543481486615841 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (276820969011867641384403143785007790482656061201523764121123629361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP2 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (276820969011867641384403143785007790482656061201523764121123629361) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (276820969011867641384403143785007790482656061201523764121123629361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (276820969011867641384403143785007790482656061201523764121123629361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP2 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 2 q11EdgeS003G038082P06AtanP2 q11EdgeS003G038082P06AtanP3 q11EdgeS003G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6060fcf626948d4 : q11EdgeS003G038082P06AtanP4 = N3.frac (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP4_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP4 = N3.frac (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6060fcf626948d4
  have hBridge2 : q11EdgeS003G038082P06AtanP3 = N3.frac (276820969011867641384403143785007790482656061201523764121123629361) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_af3f6502538eaf60
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (276820969011867641384403143785007790482656061201523764121123629361 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP3 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP3 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 3 q11EdgeS003G038082P06AtanP3 q11EdgeS003G038082P06AtanP4 q11EdgeS003G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dceaa54b0d2cad31 : q11EdgeS003G038082P06AtanP5 = N3.frac (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP5_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP5 = N3.frac (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dceaa54b0d2cad31
  have hBridge2 : q11EdgeS003G038082P06AtanP4 = N3.frac (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6060fcf626948d4
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1804119550249654024569090258811267069492522215595913236441007248046591618560018712137281 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP4 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP4 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 4 q11EdgeS003G038082P06AtanP4 q11EdgeS003G038082P06AtanP5 q11EdgeS003G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_67c348ded70acb2d : q11EdgeS003G038082P06AtanP6 = N3.frac (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanP6_exact : (q11EdgeS003G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P06AtanP6 = N3.frac (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67c348ded70acb2d
  have hBridge2 : q11EdgeS003G038082P06AtanP5 = N3.frac (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dceaa54b0d2cad31
  have hBridge3 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-80729667561 : Int) * (-80729667561 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6517279224509575688721 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P06AtanDown ^ 2) = (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanDown) := pow_two q11EdgeS003G038082P06AtanDown
  have hBridge10 : (q11EdgeS003G038082P06AtanDown ^ 2) = N3.frac (6517279224509575688721) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11757950863373629649865605713393217433001142814753013491135256574219852522964037555587885758661946407475307601 : Int) * (6517279224509575688721 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P06AtanP5 * (q11EdgeS003G038082P06AtanDown ^ 2)) = N3.frac (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P06AtanP5 * (q11EdgeS003G038082P06AtanDown ^ 2)) = q11EdgeS003G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P06AtanDown ^ 2) 5 q11EdgeS003G038082P06AtanP5 q11EdgeS003G038082P06AtanP6 q11EdgeS003G038082P06AtanP5_exact hBridge19
def q11EdgeS003G038082P06AtanSeries : QI := ⟨((-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081 : Rat) / (5005 * 2 ^ 520)), ((-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G038082P06AtanShifted : QI := ⟨((639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607 : Rat) / (477313995361328125 * 2 ^ 520)), ((127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G038082P06AtanPositive : QI := ⟨((386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Rat) / (95462799072265625 * 2 ^ 520)), ((1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G038082P06AtanValue : QI := ⟨((40559623549 : Rat) / 34359738368), ((648953976785 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_60f4ca92c8ea6cb0 : q11EdgeS003G038082P06AtanSeries.lo = N3.frac (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f79371e6e3a3297 : q11EdgeS003G038082P06AtanSeries.hi = N3.frac (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanSeries_exact : atser q11EdgeS003G038082P06AtanRatio = q11EdgeS003G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P06AtanRatio q11EdgeS003G038082P06AtanDown q11EdgeS003G038082P06AtanUp q11EdgeS003G038082P06AtanH0 q11EdgeS003G038082P06AtanP6 q11EdgeS003G038082P06AtanSeries
    q11EdgeS003G038082P06AtanDown_exact q11EdgeS003G038082P06AtanUp_exact q11EdgeS003G038082P06AtanH0_exact q11EdgeS003G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06AtanDown = N3.frac (-80729667561) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P06AtanUp = N3.frac (-10091208445) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G038082P06AtanH0 = N3.frac (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e858be52cf1aa257
  have hBridge7 : q11EdgeS003G038082P06AtanP6 = N3.frac (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_67c348ded70acb2d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-80729667561 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80729667560 rfl
  have hBridge11 : q11EdgeS003G038082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-80729667561 : Int) * (992385453762800248447786031351171627341410265627168231527043360556323662248832814634058410771243828723765534533147572521197 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-80114947774643000605637972577439609123127428992993996500998489878944269269666318785675471369818495911342414502970468864590372435790517 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) = N3.frac (-80114947774643000605637972577439609123127428992993996500998489878944269269666318785675471369818495911342414502970468864590372435790517) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G038082P06AtanDown) = N3.frac (80729667561) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-80729667561) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (80729667561 : Int) * (76629848884669384975690800410453166635105141342158356540975363214327911853230629262849121866716587568354689453010203197580901268321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) = N3.frac (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat)) = N3.frac (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-80114947774643000605637972577439609123127428992993996500998489878944269269666318785675471369818495911342414502970468864590372435790517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) - (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat))) = N3.frac (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-80114947774643000605637972577439609123127428992993996500998489878944269269666318785675471369818495911342414502970468864590372435790517 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (6186302225709026078481846383461886491811775052834361477771050946983920715954620124252648096000805864997619443276906634881765358794317590635081 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1259089375723963133511535914797612960969873119221052316814225629789501474988043748447491052359119208746573758087003903116308757117747993950178799685204513222711 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) + (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat))) = N3.frac (-1259089375723963133511535914797612960969873119221052316814225629789501474988043748447491052359119208746573758087003903116308757117747993950178799685204513222711) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-10091208445 : Int) * 1099511627776 - (-80729667561 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G038082P06AtanUp - q11EdgeS003G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1259089375723963133511535914797612960969873119221052316814225629789501474988043748447491052359119208746573758087003903116308757117747993950178799685204513222711 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) + (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P06AtanUp - q11EdgeS003G038082P06AtanDown)) = N3.frac (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G038082P06AtanSeries.lo = N3.frac (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f4ca92c8ea6cb0
  have hBridge53 : q11EdgeS003G038082P06AtanSeries.hi = N3.frac (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f79371e6e3a3297
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) - (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat))) = q11EdgeS003G038082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G038082P06AtanDown * q11EdgeS003G038082P06AtanH0) + (((-q11EdgeS003G038082P06AtanDown) * q11EdgeS003G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P06AtanUp - q11EdgeS003G038082P06AtanDown)) = q11EdgeS003G038082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_fb976541186100e5 : q11EdgeS003G038082P06AtanShifted.lo = N3.frac (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_447990f7a17a6627 : q11EdgeS003G038082P06AtanShifted.hi = N3.frac (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanShifted_exact : atanS q11EdgeS003G038082P06AtanReduced = q11EdgeS003G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P06AtanReduced q11EdgeS003G038082P06AtanRatio q11EdgeS003G038082P06AtanIndex q11EdgeS003G038082P06AtanSeries q11EdgeS003G038082P06AtanShifted
    q11EdgeS003G038082P06AtanIndex_exact q11EdgeS003G038082P06AtanRatio_exact q11EdgeS003G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P06AtanSeries.lo = N3.frac (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_60f4ca92c8ea6cb0
  have hBridge9 : q11EdgeS003G038082P06AtanSeries.hi = N3.frac (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f79371e6e3a3297
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1259089375723967896964249710747693391991588384873651011881016312247839358697272926066442337416614883285607678707519951283280080335856852909505071309749302235081 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G038082P06AtanSeries.lo) = N3.frac (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1259089375708338782017204373679548066834758321860780583110187449179451394405118762894698125430417076700740980771348969326046116970156276831903961817246530891831 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G038082P06AtanSeries.hi) = N3.frac (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P06AtanShifted.lo = N3.frac (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb976541186100e5
  have hBridge21 : q11EdgeS003G038082P06AtanShifted.hi = N3.frac (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_447990f7a17a6627
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G038082P06AtanSeries.lo) = q11EdgeS003G038082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G038082P06AtanSeries.hi) = q11EdgeS003G038082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1aa1a234bd8c2dda : q11EdgeS003G038082P06AtanPositive.lo = N3.frac (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19cc4918bcd9ed12 : q11EdgeS003G038082P06AtanPositive.hi = N3.frac (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P06AtanPositive_exact : atanP q11EdgeS003G038082P06AtanMagnitude = q11EdgeS003G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P06AtanMagnitude q11EdgeS003G038082P06AtanReduced q11EdgeS003G038082P06AtanShifted q11EdgeS003G038082P06AtanPositive
    q11EdgeS003G038082P06AtanReduced_exact q11EdgeS003G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06AtanMagnitude = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (6698730240397411165281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3942396781547411165280 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P06AtanShifted.lo = N3.frac (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fb976541186100e5
  have hBridge24 : q11EdgeS003G038082P06AtanShifted.hi = N3.frac (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_447990f7a17a6627
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (127906518847081376057145282408419605937375558723374817839527840583929022464126249449189624559341136176781601326503573176934509779299190621690286580424909197250442630870670309 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P06AtanShifted.hi) = N3.frac (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (639532594233916371732772263443177000026789038031912043976592218732805380524446344293910689763463413193697339648252893962650239842602124056018513660460416515008262643775337607 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P06AtanShifted.lo) = N3.frac (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P06AtanPositive.lo = N3.frac (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1aa1a234bd8c2dda
  have hBridge46 : q11EdgeS003G038082P06AtanPositive.hi = N3.frac (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19cc4918bcd9ed12
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P06AtanShifted.hi) = q11EdgeS003G038082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P06AtanShifted.lo) = q11EdgeS003G038082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P06AtanValue_exact : atanI q11EdgeS003G038082P06AtanArgument = q11EdgeS003G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P06AtanArgument q11EdgeS003G038082P06AtanMagnitude q11EdgeS003G038082P06AtanPositive q11EdgeS003G038082P06AtanValue
    q11EdgeS003G038082P06AtanMagnitude_exact q11EdgeS003G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06AtanArgument = N3.frac (6698730240397411165281) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (6698730240397411165281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6698730240397411165281 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P06AtanPositive.lo = N3.frac (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1aa1a234bd8c2dda
  have hBridge10 : q11EdgeS003G038082P06AtanPositive.hi = N3.frac (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_19cc4918bcd9ed12
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1297907953568 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 322589245635961308578315416934959519378462836067124539664043609805412187076975241431493572295035715750561017398061052645154449272609054584738471905282251483786796942925758464 rfl
  have hInt13 : (386790658452040777942254020433033693105500726030667994557978433342129136517756009497668285389545249411811217029004273365515028342028189276245352796877645117049222252065907739 : Int) * 1099511627776 < ((1297907953568 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5077154214442492610004871717483155758423032741786245763233856141010805943132681512321763946787290380242739683107710462868198107634073259899713706414286116213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P06AtanPositive.lo) = N3.frac (1297907953568) 1099511627776 := root129_rdn_cert (1297907953568 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1297907953570 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1613445723207279173117305878641445947451049925919693720272153043217185538124501079007508763673845157906616054480287480406914334020491270793279533442773826289444454360204443647 rfl
  have hInt17 : (1933953292261694398272415910760349590217300392954613084889361297617708184020646887089039434806471212822862135535331913902867544691063994511360249410558433252606016411199966073 : Int) * 1099511627776 ≤ (1297907953570 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 24886276044739832824295564620767428233379418124860206864234286514929426976038535711567917535269872747402730925556335133198902880724368429911394615708861710555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G038082P06AtanPositive.hi) = N3.frac (1297907953570) 1099511627776 := root129_rup_cert (1297907953570 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P06AtanValue.lo = N3.frac (40559623549) (34359738368) := rfl
  have hBridge20 : q11EdgeS003G038082P06AtanValue.hi = N3.frac (648953976785) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1297907953568 : Int) * 34359738368 = (40559623549 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P06AtanPositive.lo) = q11EdgeS003G038082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1297907953570 : Int) * 549755813888 = (648953976785 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P06AtanPositive.hi) = q11EdgeS003G038082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P06 : EV := ⟨⟨((-69594407585 : Rat) / 274877906944), ((-278377630337 : Rat) / 1099511627776)⟩, ⟨((691270340987 : Rat) / 2199023255552), ((691270340989 : Rat) / 2199023255552)⟩, ⟨((40559623549 : Rat) / 34359738368), ((648953976785 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G038082P06AtU_exact : edge q11EdgeS003G038082P06U q11EdgeS003G038082Y = q11EdgeS003G038082P06 := by
  refine q11Edge082_exact q11EdgeS003G038082P06U q11EdgeS003G038082Y q11EdgeS003G038082P06LogArgument q11EdgeS003G038082P06AtanArgument q11EdgeS003G038082P06LogValue q11EdgeS003G038082P06AtanValue q11EdgeS003G038082P06
    q11EdgeS003G038082P06LogArgument_exact q11EdgeS003G038082P06AtanArgument_exact q11EdgeS003G038082P06LogValue_exact q11EdgeS003G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P06U = N3.frac (6698730240397411165281) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (6698730240397411165281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6698730240397411165281 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P06LogValue.lo = N3.frac (691270340987) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P06LogValue.hi = N3.frac (691270340989) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (691270340987 : Int) * (2199023255552 : Int) = (691270340987 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) = N3.frac (691270340987) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (691270340989 : Int) * (2199023255552 : Int) = (691270340989 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) = N3.frac (691270340989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P06AtanValue.lo = N3.frac (40559623549) (34359738368) := rfl
  have hBridge37 : q11EdgeS003G038082P06AtanValue.hi = N3.frac (648953976785) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((691270340987 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1507752914565 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1507752914565) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2326456389222373380812217253888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6698730240397411165281 : Int) * (-1507752914565 : Int) * (2326456389222373380812217253888000 : Int) = (-2020006008768779957666620137443553 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2020006008768779957666620137443553) (2326456389222373380812217253888000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (283991258449996750587428864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (40559623549 : Int) * (283991258449996750587428864 : Int) = (174681011666357941341640625 : Int) * 1057949879951762969 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.lo) = N3.frac (174681011666357941341640625) (283991258449996750587428864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2326456389222373380812217253888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (283991258449996750587428864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2326456389222373380812217253888000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2020006008768779957666620137443553 : Int) * 283991258449996750587428864 + (174681011666357941341640625 : Int) * 2326456389222373380812217253888000) * (2326456389222373380812217253888000 : Int) = (-589019161197975702195900137443553 : Int) * 2326456389222373380812217253888000 * 283991258449996750587428864 := rfl
  have hBridge57 : ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.lo)) = N3.frac (-589019161197975702195900137443553) (2326456389222373380812217253888000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((691270340989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1507752914563 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1507752914563) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6698730240397411165281 : Int) * (-1507752914563 : Int) * (11632281946111866904061086269440000 : Int) = (-10100030043830502327852305864887203 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10100030043830502327852305864887203) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (648953976785 : Int) * (4543860135199948009398861824 : Int) = (2794896186666033832495703125 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.hi) = N3.frac (2794896186666033832495703125) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10100030043830502327852305864887203 : Int) * 4543860135199948009398861824 + (2794896186666033832495703125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-2945095805965455716663305864887203 : Int) * 11632281946111866904061086269440000 * 4543860135199948009398861824 := rfl
  have hBridge77 : ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.hi)) = N3.frac (-2945095805965455716663305864887203) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2326456389222373380812217253888000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-278377630340 : Int) * 2326456389222373380812217253888000 ≤ (-589019161197975702195900137443553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1036614543688685904500505414991872 rfl
  have hInt80 : (-589019161197975702195900137443553 : Int) * 1099511627776 < ((-278377630340 : Int)+1) * 2326456389222373380812217253888000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1289841845533687476311711838896127 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.lo))) = N3.frac (-278377630340) 1099511627776 := root129_rdn_cert (-278377630340 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-278377630337 : Int)-1) * 11632281946111866904061086269440000 < (-2945095805965455716663305864887203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8771655159657505653399693108969471 rfl
  have hInt84 : (-2945095805965455716663305864887203 : Int) * 1099511627776 ≤ (-278377630337 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2860626786454361250661393160470528 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.hi))) = N3.frac (-278377630337) 1099511627776 := root129_rup_cert (-278377630337 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P06.g.lo = N3.frac (-69594407585) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-278377630340 : Int) * 274877906944 = (-69594407585 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.lo))) = q11EdgeS003G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P06.g.hi = N3.frac (-278377630337) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-278377630337 : Int) * 1099511627776 = (-278377630337 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P06AtanValue.hi))) = q11EdgeS003G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P06.l.lo = N3.frac (691270340987) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (691270340987 : Int) * 2199023255552 = (691270340987 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.lo) = q11EdgeS003G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P06.l.hi = N3.frac (691270340989) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (691270340989 : Int) * 2199023255552 = (691270340989 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P06LogValue.hi) = q11EdgeS003G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P06.a.lo = N3.frac (40559623549) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (40559623549 : Int) * 34359738368 = (40559623549 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS003G038082P06AtanValue.lo = q11EdgeS003G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P06.a.hi = N3.frac (648953976785) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (648953976785 : Int) * 549755813888 = (648953976785 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G038082P06AtanValue.hi = q11EdgeS003G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P06_exact : edge (q11EdgeS003G038082X - pinnedEdge 6) q11EdgeS003G038082Y = q11EdgeS003G038082P06 := by
  rw [q11EdgeS003G038082P06U_exact]
  exact q11EdgeS003G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
