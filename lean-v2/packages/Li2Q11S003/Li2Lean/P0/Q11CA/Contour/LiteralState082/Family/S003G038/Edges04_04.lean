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
def q11EdgeS003G038082P04U : Rat := ((8021167590337114876531 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082P04LogArgument : Rat := ((71936503648650522586910764100558511374593961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082P04AtanArgument : Rat := ((8021167590337114876531 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082P04U_exact : q11EdgeS003G038082X - pinnedEdge 4 = q11EdgeS003G038082P04U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (24 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (8021167590337114876531 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 4) = N3.frac (8021167590337114876531) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P04U = N3.frac (8021167590337114876531) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8021167590337114876531 : Int) * 5289749399758814845000 = (8021167590337114876531 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 4) = q11EdgeS003G038082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P04LogArgument_exact : q11EdgeS003G038082P04U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P04LogArgument := by
  have hBridge1 : q11EdgeS003G038082P04U = N3.frac (8021167590337114876531) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8021167590337114876531 : Int) * (8021167590337114876531 : Int) * (27981448712248741942157856278992374025000000 : Int) = (64339129512274517943588264100558511374593961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082P04U * q11EdgeS003G038082P04U) = N3.frac (64339129512274517943588264100558511374593961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04U ^ 2) = (q11EdgeS003G038082P04U * q11EdgeS003G038082P04U) := pow_two q11EdgeS003G038082P04U
  have hBridge8 : (q11EdgeS003G038082P04U ^ 2) = N3.frac (64339129512274517943588264100558511374593961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((64339129512274517943588264100558511374593961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P04U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P04LogArgument = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 = (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P04U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P04AtanArgument_exact : q11EdgeS003G038082P04U / q11EdgeS003G038082Y = q11EdgeS003G038082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P04U = N3.frac (8021167590337114876531) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8021167590337114876531 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (8021167590337114876531 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P04U / q11EdgeS003G038082Y) = N3.frac (8021167590337114876531) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P04AtanArgument = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8021167590337114876531 : Int) * 2756333458850000000000 = (8021167590337114876531 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P04U / q11EdgeS003G038082Y) = q11EdgeS003G038082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P04LogK : Int := 1
def q11EdgeS003G038082P04LogDown : Rat := ((1413347518861 : Rat) / 1099511627776)
def q11EdgeS003G038082P04LogUp : Rat := ((706673759431 : Rat) / 549755813888)
def q11EdgeS003G038082P04LogY : Rat := ((313835891085 : Rat) / 2512859146637)
theorem q11EdgeS003G038082P04LogK_exact : logRed q11EdgeS003G038082P04LogArgument = q11EdgeS003G038082P04LogK := by
  have hBridge1 : q11EdgeS003G038082P04LogArgument = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9245045500558226437034356535327752114711641 : Int) * 71936503648650522586910764100558511374593961 + (-23767756138077362719243870426779026838851399 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P04LogArgument.num = (71936503648650522586910764100558511374593961 : Int) ∧ q11EdgeS003G038082P04LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (9245045500558226437034356535327752114711641) (-23767756138077362719243870426779026838851399) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 71936503648650522586910764100558511374593961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (71936503648650522586910764100558511374593961 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 71936503648650522586910764100558511374593961 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (71936503648650522586910764100558511374593961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P04LogArgument / pow2z (1 : Int)) = N3.frac (71936503648650522586910764100558511374593961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (71936503648650522586910764100558511374593961 : Int) * 3 ≤ (4 : Int) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8042078752038367776530557930263458076218117 rfl
  have hBridge42 : (q11EdgeS003G038082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (55962897424497483884315712557984748050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55962897424497483884315712557984748049999999 rfl
  have hInt45 : (2 : Int) * 55962897424497483884315712557984748050000000 ≤ (71936503648650522586910764100558511374593961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103883716096956599992100867185706038023781883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 71936503648650522586910764100558511374593961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G038082P04LogDown_exact : rdn (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK) = q11EdgeS003G038082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogArgument = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55962897424497483884315712557984748050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71936503648650522586910764100558511374593961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK) = N3.frac (71936503648650522586910764100558511374593961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55962897424497483884315712557984748050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1413347518861 : Int) * 55962897424497483884315712557984748050000000 ≤ (71936503648650522586910764100558511374593961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55733347652363570836030141463509379119460736 rfl
  have hInt18 : (71936503648650522586910764100558511374593961 : Int) * 1099511627776 < ((1413347518861 : Int)+1) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229549772133913048285571094475368930539263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK)) = N3.frac (1413347518861) 1099511627776 := root129_rdn_cert (1413347518861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P04LogDown = N3.frac (1413347518861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1413347518861 : Int) * 1099511627776 = (1413347518861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK)) = q11EdgeS003G038082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P04LogUp_exact : rup (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK) = q11EdgeS003G038082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogArgument = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55962897424497483884315712557984748050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71936503648650522586910764100558511374593961 : Int) * 1 * (55962897424497483884315712557984748050000000 : Int) = (71936503648650522586910764100558511374593961 : Int) * 27981448712248741942157856278992374025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK) = N3.frac (71936503648650522586910764100558511374593961) (55962897424497483884315712557984748050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (55962897424497483884315712557984748050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1413347518862 : Int)-1) * 55962897424497483884315712557984748050000000 < (71936503648650522586910764100558511374593961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55733347652363570836030141463509379119460735 rfl
  have hInt18 : (71936503648650522586910764100558511374593961 : Int) * 1099511627776 ≤ (1413347518862 : Int) * 55962897424497483884315712557984748050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 229549772133913048285571094475368930539264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK)) = N3.frac (1413347518862) 1099511627776 := root129_rup_cert (1413347518862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P04LogUp = N3.frac (706673759431) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1413347518862 : Int) * 549755813888 = (706673759431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P04LogArgument / pow2z q11EdgeS003G038082P04LogK)) = q11EdgeS003G038082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P04LogY_exact : logCoordinate q11EdgeS003G038082P04LogDown = q11EdgeS003G038082P04LogY := by
  have hBridge1 : q11EdgeS003G038082P04LogDown = N3.frac (1413347518861) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1413347518861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (313835891085 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P04LogDown - (1 : Rat)) = N3.frac (313835891085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1413347518861 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2512859146637 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P04LogDown + (1 : Rat)) = N3.frac (2512859146637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (313835891085 : Int) * 1099511627776 * (2512859146637 : Int) = (313835891085 : Int) * 1099511627776 * (2512859146637 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P04LogDown - (1 : Rat)) / (q11EdgeS003G038082P04LogDown + (1 : Rat))) = N3.frac (313835891085) (2512859146637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P04LogDown = ((q11EdgeS003G038082P04LogDown - (1 : Rat)) / (q11EdgeS003G038082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P04LogDown = N3.frac (313835891085) (2512859146637) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt23 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (313835891085 : Int) * 2512859146637 = (313835891085 : Int) * 2512859146637 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P04LogDown = q11EdgeS003G038082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P04LogH0 : Rat := ((111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164 : Rat) / 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339)
def q11EdgeS003G038082P04LogH1 : Rat := ((17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571 : Rat) / 52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593)
def q11EdgeS003G038082P04LogH2 : Rat := ((2800736531533945355302664388096700247302095580580154660069292804825925841824 : Rat) / 13847506064570148926430859918920058004773017532739713122518910860955113698495)
def q11EdgeS003G038082P04LogH3 : Rat := ((63426495757772543902333366114735162286460268137953 : Rat) / 438596607544670566348103232796830660302853840966971)
def q11EdgeS003G038082P04LogH4 : Rat := ((70345508698007594394802484 : Rat) / 625131647992885954972567131)
def q11EdgeS003G038082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P04LogP1 : Rat := ((98492966533115982477225 : Rat) / 6314461090837231868409769)
def q11EdgeS003G038082P04LogP2 : Rat := ((9700864456493504956584486171356873247643700625 : Rat) / 39872418867697324213463930254257332754804894633361)
def q11EdgeS003G038082P04LogP3 : Rat := ((955466918255709148511633484404441304760851752765188230417653780765625 : Rat) / 251772837537639071389651998525819236450418500595267511318525652017365703609)
def q11EdgeS003G038082P04LogP4 : Rat := ((94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625 : Rat) / 1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321)
def q11EdgeS003G038082P04LogP5 : Rat := ((9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625 : Rat) / 10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849)
def q11EdgeS003G038082P04LogP6 : Rat := ((912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625 : Rat) / 63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881)
theorem q11EdgeS003G038082P04LogH6_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 6 0 = q11EdgeS003G038082P04LogH6 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P04LogH5_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 5 1 = q11EdgeS003G038082P04LogH5 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6314461090837231868409769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH6)) = q11EdgeS003G038082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 5 0 q11EdgeS003G038082P04LogH6 q11EdgeS003G038082P04LogH5 q11EdgeS003G038082P04LogH6_exact hBridge32
theorem q11EdgeS003G038082P04LogH4_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 4 2 = q11EdgeS003G038082P04LogH4 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH4 = N3.frac (70345508698007594394802484) (625131647992885954972567131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (69459071999209550552507459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (1 : Int) * (69459071999209550552507459 : Int) = (98492966533115982477225 : Int) * 6314461090837231868409769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH5) = N3.frac (98492966533115982477225) (69459071999209550552507459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (69459071999209550552507459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (625131647992885954972567131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 69459071999209550552507459 + (98492966533115982477225 : Int) * 9) * (625131647992885954972567131 : Int) = (70345508698007594394802484 : Int) * 9 * 69459071999209550552507459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH5)) = N3.frac (70345508698007594394802484) (625131647992885954972567131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (625131647992885954972567131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (625131647992885954972567131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70345508698007594394802484 : Int) * 625131647992885954972567131 = (70345508698007594394802484 : Int) * 625131647992885954972567131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH5)) = q11EdgeS003G038082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 4 1 q11EdgeS003G038082P04LogH5 q11EdgeS003G038082P04LogH4 q11EdgeS003G038082P04LogH5_exact hBridge32
theorem q11EdgeS003G038082P04LogH3_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 3 3 = q11EdgeS003G038082P04LogH3 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH3 = N3.frac (63426495757772543902333366114735162286460268137953) (438596607544670566348103232796830660302853840966971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH4 = N3.frac (70345508698007594394802484) (625131647992885954972567131) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (625131647992885954972567131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (70345508698007594394802484 : Int) * (438596607544670566348103232796830660302853840966971 : Int) = (769837537105320138318618572330782243195433714100 : Int) * 6314461090837231868409769 * 625131647992885954972567131 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH4) = N3.frac (769837537105320138318618572330782243195433714100) (438596607544670566348103232796830660302853840966971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 438596607544670566348103232796830660302853840966971 + (769837537105320138318618572330782243195433714100 : Int) * 7) * (438596607544670566348103232796830660302853840966971 : Int) = (63426495757772543902333366114735162286460268137953 : Int) * 7 * 438596607544670566348103232796830660302853840966971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH4)) = N3.frac (63426495757772543902333366114735162286460268137953) (438596607544670566348103232796830660302853840966971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63426495757772543902333366114735162286460268137953 : Int) * 438596607544670566348103232796830660302853840966971 = (63426495757772543902333366114735162286460268137953 : Int) * 438596607544670566348103232796830660302853840966971 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH4)) = q11EdgeS003G038082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 3 2 q11EdgeS003G038082P04LogH4 q11EdgeS003G038082P04LogH3 q11EdgeS003G038082P04LogH4_exact hBridge32
theorem q11EdgeS003G038082P04LogH2_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 2 4 = q11EdgeS003G038082P04LogH2 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH2 = N3.frac (2800736531533945355302664388096700247302095580580154660069292804825925841824) (13847506064570148926430859918920058004773017532739713122518910860955113698495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH3 = N3.frac (63426495757772543902333366114735162286460268137953) (438596607544670566348103232796830660302853840966971) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (438596607544670566348103232796830660302853840966971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2769501212914029785286171983784011600954603506547942624503782172191022739699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (63426495757772543902333366114735162286460268137953 : Int) * (2769501212914029785286171983784011600954603506547942624503782172191022739699 : Int) = (6247063723983114003298480862537729269498414806442407113102126526980620425 : Int) * 6314461090837231868409769 * 438596607544670566348103232796830660302853840966971 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH3) = N3.frac (6247063723983114003298480862537729269498414806442407113102126526980620425) (2769501212914029785286171983784011600954603506547942624503782172191022739699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2769501212914029785286171983784011600954603506547942624503782172191022739699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13847506064570148926430859918920058004773017532739713122518910860955113698495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2769501212914029785286171983784011600954603506547942624503782172191022739699 + (6247063723983114003298480862537729269498414806442407113102126526980620425 : Int) * 5) * (13847506064570148926430859918920058004773017532739713122518910860955113698495 : Int) = (2800736531533945355302664388096700247302095580580154660069292804825925841824 : Int) * 5 * 2769501212914029785286171983784011600954603506547942624503782172191022739699 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH3)) = N3.frac (2800736531533945355302664388096700247302095580580154660069292804825925841824) (13847506064570148926430859918920058004773017532739713122518910860955113698495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13847506064570148926430859918920058004773017532739713122518910860955113698495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13847506064570148926430859918920058004773017532739713122518910860955113698495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2800736531533945355302664388096700247302095580580154660069292804825925841824 : Int) * 13847506064570148926430859918920058004773017532739713122518910860955113698495 = (2800736531533945355302664388096700247302095580580154660069292804825925841824 : Int) * 13847506064570148926430859918920058004773017532739713122518910860955113698495 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH3)) = q11EdgeS003G038082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 2 3 q11EdgeS003G038082P04LogH3 q11EdgeS003G038082P04LogH2 q11EdgeS003G038082P04LogH3_exact hBridge32
theorem q11EdgeS003G038082P04LogH1_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 1 5 = q11EdgeS003G038082P04LogH1 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH1 = N3.frac (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571) (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH2 = N3.frac (2800736531533945355302664388096700247302095580580154660069292804825925841824) (13847506064570148926430859918920058004773017532739713122518910860955113698495) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13847506064570148926430859918920058004773017532739713122518910860955113698495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (2800736531533945355302664388096700247302095580580154660069292804825925841824 : Int) * (17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531 : Int) = (55170569893689643078851595794805001366126473531275748965307651725369215839833732598046178206491680 : Int) * 6314461090837231868409769 * 13847506064570148926430859918920058004773017532739713122518910860955113698495 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH2) = N3.frac (55170569893689643078851595794805001366126473531275748965307651725369215839833732598046178206491680) (17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531 + (55170569893689643078851595794805001366126473531275748965307651725369215839833732598046178206491680 : Int) * 3) * (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 : Int) = (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571 : Int) * 3 * 17487907649972161269341722129709601973976133847298627848679664243480661159523411750015214724755719531 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH2)) = N3.frac (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571) (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571 : Int) * 52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 = (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571 : Int) * 52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH2)) = q11EdgeS003G038082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 1 4 q11EdgeS003G038082P04LogH2 q11EdgeS003G038082P04LogH1 q11EdgeS003G038082P04LogH2_exact hBridge32
theorem q11EdgeS003G038082P04LogH0_exact : hsum (q11EdgeS003G038082P04LogY ^ 2) 0 6 = q11EdgeS003G038082P04LogH0 := by
  have hBridge1 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt2 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge6 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge8 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P04LogH0 = N3.frac (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164) (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P04LogH1 = N3.frac (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571) (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593) := rfl
  have hInt19 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (98492966533115982477225 : Int) * (17653419359653230198578276917094016978074513267892455095575587198656768807042912947809353259375194571 : Int) * (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) = (579579214061795793247579842477183905688647810037379777910392641108665427802176723300724650436860821099971251788353650381825 : Int) * 6314461090837231868409769 * 52463722949916483808025166389128805921928401541895883546038992730441983478570235250045644174267158593 := rfl
  have hBridge23 : ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH1) = N3.frac (579579214061795793247579842477183905688647810037379777910392641108665427802176723300724650436860821099971251788353650381825) (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 + (579579214061795793247579842477183905688647810037379777910392641108665427802176723300724650436860821099971251788353650381825 : Int) * 1) * (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) = (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164 : Int) * 1 * 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH1)) = N3.frac (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164) (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164 : Int) * 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 = (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164 : Int) * 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P04LogY ^ 2) * q11EdgeS003G038082P04LogH1)) = q11EdgeS003G038082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 0 5 q11EdgeS003G038082P04LogH1 q11EdgeS003G038082P04LogH0 q11EdgeS003G038082P04LogH1_exact hBridge32
theorem q11EdgeS003G038082P04LogP0_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P04LogP0 := by
  have hBridge1 : q11EdgeS003G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P04LogP1_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P04LogP1 := by
  have hBridge1 : q11EdgeS003G038082P04LogP1 = N3.frac (98492966533115982477225) (6314461090837231868409769) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (98492966533115982477225 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 1 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP0 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98492966533115982477225 : Int) * 6314461090837231868409769 = (98492966533115982477225 : Int) * 6314461090837231868409769 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP0 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 0 q11EdgeS003G038082P04LogP0 q11EdgeS003G038082P04LogP1 q11EdgeS003G038082P04LogP0_exact hBridge19
theorem q11EdgeS003G038082P04LogP2_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P04LogP2 := by
  have hBridge1 : q11EdgeS003G038082P04LogP2 = N3.frac (9700864456493504956584486171356873247643700625) (39872418867697324213463930254257332754804894633361) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP1 = N3.frac (98492966533115982477225) (6314461090837231868409769) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39872418867697324213463930254257332754804894633361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98492966533115982477225 : Int) * (98492966533115982477225 : Int) * (39872418867697324213463930254257332754804894633361 : Int) = (9700864456493504956584486171356873247643700625 : Int) * 6314461090837231868409769 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP1 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (9700864456493504956584486171356873247643700625) (39872418867697324213463930254257332754804894633361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39872418867697324213463930254257332754804894633361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39872418867697324213463930254257332754804894633361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9700864456493504956584486171356873247643700625 : Int) * 39872418867697324213463930254257332754804894633361 = (9700864456493504956584486171356873247643700625 : Int) * 39872418867697324213463930254257332754804894633361 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP1 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 1 q11EdgeS003G038082P04LogP1 q11EdgeS003G038082P04LogP2 q11EdgeS003G038082P04LogP1_exact hBridge19
theorem q11EdgeS003G038082P04LogP3_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P04LogP3 := by
  have hBridge1 : q11EdgeS003G038082P04LogP3 = N3.frac (955466918255709148511633484404441304760851752765188230417653780765625) (251772837537639071389651998525819236450418500595267511318525652017365703609) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP2 = N3.frac (9700864456493504956584486171356873247643700625) (39872418867697324213463930254257332754804894633361) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (39872418867697324213463930254257332754804894633361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (251772837537639071389651998525819236450418500595267511318525652017365703609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9700864456493504956584486171356873247643700625 : Int) * (98492966533115982477225 : Int) * (251772837537639071389651998525819236450418500595267511318525652017365703609 : Int) = (955466918255709148511633484404441304760851752765188230417653780765625 : Int) * 39872418867697324213463930254257332754804894633361 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP2 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (955466918255709148511633484404441304760851752765188230417653780765625) (251772837537639071389651998525819236450418500595267511318525652017365703609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (251772837537639071389651998525819236450418500595267511318525652017365703609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (251772837537639071389651998525819236450418500595267511318525652017365703609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (955466918255709148511633484404441304760851752765188230417653780765625 : Int) * 251772837537639071389651998525819236450418500595267511318525652017365703609 = (955466918255709148511633484404441304760851752765188230417653780765625 : Int) * 251772837537639071389651998525819236450418500595267511318525652017365703609 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP2 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 2 q11EdgeS003G038082P04LogP2 q11EdgeS003G038082P04LogP3 q11EdgeS003G038082P04LogP2_exact hBridge19
theorem q11EdgeS003G038082P04LogP4_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P04LogP4 := by
  have hBridge1 : q11EdgeS003G038082P04LogP4 = N3.frac (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625) (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP3 = N3.frac (955466918255709148511633484404441304760851752765188230417653780765625) (251772837537639071389651998525819236450418500595267511318525652017365703609) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (251772837537639071389651998525819236450418500595267511318525652017365703609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (955466918255709148511633484404441304760851752765188230417653780765625 : Int) * (98492966533115982477225 : Int) * (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 : Int) = (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625 : Int) * 251772837537639071389651998525819236450418500595267511318525652017365703609 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP3 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625) (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625 : Int) * 1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 = (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625 : Int) * 1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP3 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 3 q11EdgeS003G038082P04LogP3 q11EdgeS003G038082P04LogP4 q11EdgeS003G038082P04LogP3_exact hBridge19
theorem q11EdgeS003G038082P04LogP5_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P04LogP5 := by
  have hBridge1 : q11EdgeS003G038082P04LogP5 = N3.frac (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625) (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP4 = N3.frac (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625) (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94106771203259025320624077263652289539625910759994349358458156216036875823693709244625390625 : Int) * (98492966533115982477225 : Int) * (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 : Int) = (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625 : Int) * 1589809786361105569940156557246327452179648531572602531698151294861878287229401068183201338614156321 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP4 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625) (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625 : Int) * 10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 = (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625 : Int) * 10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP4 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 4 q11EdgeS003G038082P04LogP4 q11EdgeS003G038082P04LogP5 q11EdgeS003G038082P04LogP4_exact hBridge19
theorem q11EdgeS003G038082P04LogP6_exact : (q11EdgeS003G038082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P04LogP6 := by
  have hBridge1 : q11EdgeS003G038082P04LogP6 = N3.frac (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625) (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881) := rfl
  have hBridge2 : q11EdgeS003G038082P04LogP5 = N3.frac (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625) (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849) := rfl
  have hBridge3 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hInt4 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge8 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge10 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge9.trans hBridge8
  have hInt11 : (10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9268855066662194057882227112352936151339218997815616814561470127732601994861383302203503017698017489446820791015625 : Int) * (98492966533115982477225 : Int) * (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 : Int) = (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625 : Int) * 10038792037809453228620636314453898033111826023725153361867657370707593556581145867397230849030926081388442747197421849499849 * 6314461090837231868409769 := rfl
  have hBridge15 : (q11EdgeS003G038082P04LogP5 * (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625) (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625 : Int) * 63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 = (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625 : Int) * 63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 := rfl
  have hBridge19 : (q11EdgeS003G038082P04LogP5 * (q11EdgeS003G038082P04LogY ^ 2)) = q11EdgeS003G038082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04LogY ^ 2) 5 q11EdgeS003G038082P04LogP5 q11EdgeS003G038082P04LogP6 q11EdgeS003G038082P04LogP5_exact hBridge19
def q11EdgeS003G038082P04LogPositive : QI := ⟨((519102579543 : Rat) / 549755813888), ((1038205159095 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P04LogPositive_exact : logPos q11EdgeS003G038082P04LogArgument q11EdgeS003G038082P04LogK = q11EdgeS003G038082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P04LogArgument q11EdgeS003G038082P04LogK q11EdgeS003G038082P04LogDown q11EdgeS003G038082P04LogUp q11EdgeS003G038082P04LogY q11EdgeS003G038082P04LogH0 q11EdgeS003G038082P04LogP6 q11EdgeS003G038082P04LogPositive
    q11EdgeS003G038082P04LogDown_exact q11EdgeS003G038082P04LogUp_exact q11EdgeS003G038082P04LogY_exact q11EdgeS003G038082P04LogH0_exact q11EdgeS003G038082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04LogDown = N3.frac (1413347518861) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P04LogUp = N3.frac (706673759431) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P04LogY = N3.frac (313835891085) (2512859146637) := rfl
  have hBridge7 : q11EdgeS003G038082P04LogH0 = N3.frac (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164) (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339) := rfl
  have hBridge8 : q11EdgeS003G038082P04LogP6 = N3.frac (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625) (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1413347518861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1413347518860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2512859146637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2512859146636 rfl
  have hInt15 : (0 : Int) * 2512859146637 ≤ (313835891085 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313835891085 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G038082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (313835891085 : Int) * (111006291629965781308074579301470062269918734071014066758454623718892194550194781264670263989777047716372841470959993994880164 : Int) * (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) = (34837758449731688064877822500713353842930383697711849310709284292356908425711559938514455527933867100548435047132171865769465196730937940 : Int) * 2512859146637 * 110426712415903985514826999458992878364230086260976686980544231077783529122392604541369539339340186895272870219171640344498339 := rfl
  have hBridge21 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0) = N3.frac (34837758449731688064877822500713353842930383697711849310709284292356908425711559938514455527933867100548435047132171865769465196730937940) (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (34837758449731688064877822500713353842930383697711849310709284292356908425711559938514455527933867100548435047132171865769465196730937940 : Int) * (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) = (69675516899463376129755645001426707685860767395423698621418568584713816851423119877028911055867734201096870094264343731538930393461875880 : Int) * 1 * 277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) = N3.frac (69675516899463376129755645001426707685860767395423698621418568584713816851423119877028911055867734201096870094264343731538930393461875880) (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (159289039973821196646720788410303292050605366896242283248984849306084324478135083355930282054555124450084520062012625701294033915580865532699269643926945904675197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (313835891085 : Int) * (912917031881061988131016633611569826975930271815545927142018381463990606210343527909773647833375156369599779938147957775320751211181640625 : Int) * (159289039973821196646720788410303292050605366896242283248984849306084324478135083355930282054555124450084520062012625701294033915580865532699269643926945904675197 : Int) = (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 2512859146637 * 63389561721754397860692203307857971973849679017743097055660634502443576397766994135592790122181610390292379023538146321274242527292523797835635624881 := rfl
  have hBridge31 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) = N3.frac (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125) (159289039973821196646720788410303292050605366896242283248984849306084324478135083355930282054555124450084520062012625701294033915580865532699269643926945904675197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2512859146637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (313835891085 : Int) * (313835891085 : Int) * (6314461090837231868409769 : Int) = (98492966533115982477225 : Int) * 2512859146637 * 2512859146637 := rfl
  have hBridge36 : (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) = N3.frac (98492966533115982477225) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G038082P04LogY ^ 2) = (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogY) := pow_two q11EdgeS003G038082P04LogY
  have hBridge38 : (q11EdgeS003G038082P04LogY ^ 2) = N3.frac (98492966533115982477225) (6314461090837231868409769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6314461090837231868409769 - (98492966533115982477225 : Int) * 1) * (6314461090837231868409769 : Int) = (6215968124304115885932544 : Int) * 1 * 6314461090837231868409769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2)) = N3.frac (6215968124304115885932544) (6314461090837231868409769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (159289039973821196646720788410303292050605366896242283248984849306084324478135083355930282054555124450084520062012625701294033915580865532699269643926945904675197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6314461090837231868409769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (156804449466802399465015783173568976455213551783617276350390831069387069587833145757589059609683972195266331178724730719763333940280651109689188377095342781366272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6215968124304115885932544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 6314461090837231868409769 * (156804449466802399465015783173568976455213551783617276350390831069387069587833145757589059609683972195266331178724730719763333940280651109689188377095342781366272 : Int) = (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 159289039973821196646720788410303292050605366896242283248984849306084324478135083355930282054555124450084520062012625701294033915580865532699269643926945904675197 * (6215968124304115885932544 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))) = N3.frac (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125) (156804449466802399465015783173568976455213551783617276350390831069387069587833145757589059609683972195266331178724730719763333940280651109689188377095342781366272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (156804449466802399465015783173568976455213551783617276350390831069387069587833145757589059609683972195266331178724730719763333940280651109689188377095342781366272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * (78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 : Int) = (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 1 * 156804449466802399465015783173568976455213551783617276350390831069387069587833145757589059609683972195266331178724730719763333940280651109689188377095342781366272 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2)))) = N3.frac (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125) (78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G038082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G038082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G038082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((706673759431 : Int) * 1099511627776 - (1413347518861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1413347518861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1413347518861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1413347518861 : Int) = (1 : Int) * 1099511627776 * (1413347518861 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) / q11EdgeS003G038082P04LogDown) = N3.frac (1) (1413347518861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((69675516899463376129755645001426707685860767395423698621418568584713816851423119877028911055867734201096870094264343731538930393461875880 : Int) * 78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 - (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943) * (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) = (216550396042586977706778180692511606181938062894870671705458526970452496292288667022861146634950349473801328811829349237691265091287407270376292395708702465709985 : Int) * 277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 * 78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) = N3.frac (216550396042586977706778180692511606181938062894870671705458526970452496292288667022861146634950349473801328811829349237691265091287407270376292395708702465709985) (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G038082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((216550396042586977706778180692511606181938062894870671705458526970452496292288667022861146634950349473801328811829349237691265091287407270376292395708702465709985 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) * (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Int) = (388306373263365622998528161141438756541850515075634580323026781879262360301698596646314113680855474614926965749033305315305389791856668009917318637842764780394079090757970840341 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogK : Rat) * L2.lo)) = N3.frac (388306373263365622998528161141438756541850515075634580323026781879262360301698596646314113680855474614926965749033305315305389791856668009917318637842764780394079090757970840341) (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((69675516899463376129755645001426707685860767395423698621418568584713816851423119877028911055867734201096870094264343731538930393461875880 : Int) * 78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 + (286506130187066442781219298936443978414690347702058116800357826092200938740092496025526380248438271802354560541708570512990742178052783201339111328125 : Int) * 277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943) * (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) = (216550396048890112570893642433698430758539830419993859354903805540060368466317087675143181547511929839266970791481149569608853642573203598293453626138162914928735 : Int) * 277486774327357901667715382971212105001799555027278775720081844727952453759909717775505671387520182804295475148205299313107576837403935943 * 78402224733401199732507891586784488227606775891808638175195415534693534793916572878794529804841986097633165589362365359881666970140325554844594188547671390683136 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) = N3.frac (216550396048890112570893642433698430758539830419993859354903805540060368466317087675143181547511929839266970791481149569608853642573203598293453626138162914928735) (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1413347518861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((216550396048890112570893642433698430758539830419993859354903805540060368466317087675143181547511929839266970791481149569608853642573203598293453626138162914928735 : Int) * 1413347518861 + (1 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) * (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) = (216550396049500312440747612141602441730135335725830427475218437081611815697574639447785364958076223844244594920855557574259002769558772011296439617519597242034271 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 * 1413347518861 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) / q11EdgeS003G038082P04LogDown)) = N3.frac (216550396049500312440747612141602441730135335725830427475218437081611815697574639447785364958076223844244594920855557574259002769558772011296439617519597242034271) (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G038082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((216550396049500312440747612141602441730135335725830427475218437081611815697574639447785364958076223844244594920855557574259002769558772011296439617519597242034271 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496) * (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Int) = (388306373266662157887192338044762048675780177607684896723680422934354797294922321963222877187677563176991139417360384222147479683173249144655690276370843983726778168399469589739 : Int) * 862424472067413197057586807454629370503674534809895019927149570881628882733082301666739827853261847073964821482986018958698336671543581103290536074024385297514496 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) / q11EdgeS003G038082P04LogDown)) + ((q11EdgeS003G038082P04LogK : Rat) * L2.hi)) = N3.frac (388306373266662157887192338044762048675780177607684896723680422934354797294922321963222877187677563176991139417360384222147479683173249144655690276370843983726778168399469589739) (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1038205159086 : Int) * 411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 ≤ (388306373263365622998528161141438756541850515075634580323026781879262360301698596646314113680855474614926965749033305315305389791856668009917318637842764780394079090757970840341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22210847784870109758974828887199688778347638045663225877703536710858842221958230909677820494524494542706878857527855138486167764762044370479685314935654103782556310075516911616 rfl
  have hInt114 : (388306373263365622998528161141438756541850515075634580323026781879262360301698596646314113680855474614926965749033305315305389791856668009917318637842764780394079090757970840341 : Int) * 1099511627776 < ((1038205159086 : Int)+1) * 411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389025186640585554426352132370081314460175146573618075585971757631958885216530873202346404670490653178566935097295647859245201574009575952363168266504501544217443689924483088383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogK : Rat) * L2.lo))) = N3.frac (1038205159086) 1099511627776 := root129_rdn_cert (1038205159086 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1038205159095 : Int)-1) * 411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 < (388306373266662157887192338044762048675780177607684896723680422934354797294922321963222877187677563176991139417360384222147479683173249144655690276370843983726778168399469589739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356901013836748873468575056981131512975166517509927081034208674534454327651101417878864694881614105407180030860080751347844264249949261953377498202403655864960653228938796990463 rfl
  have hInt118 : (388306373266662157887192338044762048675780177607684896723680422934354797294922321963222877187677563176991139417360384222147479683173249144655690276370843983726778168399469589739 : Int) * 1099511627776 ≤ (1038205159095 : Int) * 411236034425455664185326961257281003238522784619281301463675294342817727438489104112024225165015147721273813954823502997731369338771620322842853581440155648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54335020588706790716751904276149490263356267109354220429466619808363399787387686233159530283401042314093783094742751649887105088822358369465355379036499783039346771061203009536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) / q11EdgeS003G038082P04LogDown)) + ((q11EdgeS003G038082P04LogK : Rat) * L2.hi))) = N3.frac (1038205159095) 1099511627776 := root129_rup_cert (1038205159095 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G038082P04LogPositive.lo = N3.frac (519102579543) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G038082P04LogPositive.hi = N3.frac (1038205159095) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1038205159086 : Int) * 549755813888 = (519102579543 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogK : Rat) * L2.lo))) = q11EdgeS003G038082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1038205159095 : Int) * 1099511627776 = (1038205159095 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P04LogY * q11EdgeS003G038082P04LogP6) / ((1 : Rat) - (q11EdgeS003G038082P04LogY ^ 2))))) + ((q11EdgeS003G038082P04LogUp - q11EdgeS003G038082P04LogDown) / q11EdgeS003G038082P04LogDown)) + ((q11EdgeS003G038082P04LogK : Rat) * L2.hi))) = q11EdgeS003G038082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G038082P04LogValue : QI := ⟨((519102579543 : Rat) / 549755813888), ((1038205159095 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P04LogValue_exact : logI q11EdgeS003G038082P04LogArgument = q11EdgeS003G038082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P04LogArgument q11EdgeS003G038082P04LogK q11EdgeS003G038082P04LogPositive q11EdgeS003G038082P04LogValue q11EdgeS003G038082P04LogK_exact q11EdgeS003G038082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04LogArgument = N3.frac (71936503648650522586910764100558511374593961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (71936503648650522586910764100558511374593961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71936503648650522586910764100558511374593960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P04LogPositive.lo = N3.frac (519102579543) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G038082P04LogPositive.hi = N3.frac (1038205159095) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P04LogValue.lo = N3.frac (519102579543) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G038082P04LogValue.hi = N3.frac (1038205159095) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (519102579543 : Int) * 549755813888 = (519102579543 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G038082P04LogPositive.lo = q11EdgeS003G038082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1038205159095 : Int) * 1099511627776 = (1038205159095 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P04LogPositive.hi = q11EdgeS003G038082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P04AtanMagnitude : Rat := ((8021167590337114876531 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082P04AtanReduced : Rat := ((2756333458850000000000 : Rat) / 8021167590337114876531)
def q11EdgeS003G038082P04AtanRatio : Rat := ((3004166245062885123469 : Rat) / 34841003820198459506124)
def q11EdgeS003G038082P04AtanDown : Rat := ((94805411901 : Rat) / 1099511627776)
def q11EdgeS003G038082P04AtanUp : Rat := ((47402705951 : Rat) / 549755813888)
def q11EdgeS003G038082P04AtanIndex : Nat := 1
theorem q11EdgeS003G038082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P04AtanArgument = q11EdgeS003G038082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P04AtanArgument = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (8021167590337114876531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8021167590337114876531 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P04AtanMagnitude = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8021167590337114876531 : Int) * 2756333458850000000000 = (8021167590337114876531 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P04AtanArgument = q11EdgeS003G038082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P04AtanMagnitude = q11EdgeS003G038082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P04AtanMagnitude = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (8021167590337114876531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5264834131487114876530 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (8021167590337114876531 : Int) = (2756333458850000000000 : Int) * 1 * (8021167590337114876531 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P04AtanMagnitude) = N3.frac (2756333458850000000000) (8021167590337114876531) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P04AtanReduced = N3.frac (2756333458850000000000) (8021167590337114876531) := rfl
  have hInt14 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 8021167590337114876531 = (2756333458850000000000 : Int) * 8021167590337114876531 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P04AtanMagnitude) = q11EdgeS003G038082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P04AtanIndex_exact : atIdx q11EdgeS003G038082P04AtanReduced = q11EdgeS003G038082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P04AtanReduced = N3.frac (2756333458850000000000) (8021167590337114876531) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (8021167590337114876531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8021167590337114876530 rfl
  have hInt12 : (1 : Int) * 8021167590337114876531 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14029500080462885123469 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8021167590337114876531 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8021167590337114876530 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 8021167590337114876531 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2012835100211344629592 rfl
  have hBridge25 : q11EdgeS003G038082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P04AtanIndex]
theorem q11EdgeS003G038082P04AtanRatio_exact : (q11EdgeS003G038082P04AtanReduced - (q11EdgeS003G038082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P04AtanReduced * ((q11EdgeS003G038082P04AtanIndex : Rat) / 4)) = q11EdgeS003G038082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P04AtanReduced = N3.frac (2756333458850000000000) (8021167590337114876531) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32084670361348459506124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 8021167590337114876531) * (32084670361348459506124 : Int) = (3004166245062885123469 : Int) * 8021167590337114876531 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P04AtanReduced - ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3004166245062885123469) (32084670361348459506124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (8021167590337114876531 : Int) = (689083364712500000000 : Int) * 8021167590337114876531 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P04AtanReduced * ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (8021167590337114876531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 8021167590337114876531 + (689083364712500000000 : Int) * 1) * (8021167590337114876531 : Int) = (8710250955049614876531 : Int) * 1 * 8021167590337114876531 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P04AtanReduced * ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8710250955049614876531) (8021167590337114876531) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32084670361348459506124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8021167590337114876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34841003820198459506124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8710250955049614876531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3004166245062885123469 : Int) * 8021167590337114876531 * (34841003820198459506124 : Int) = (3004166245062885123469 : Int) * 32084670361348459506124 * (8710250955049614876531 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P04AtanReduced - ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P04AtanReduced * ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3004166245062885123469) (34841003820198459506124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P04AtanRatio = N3.frac (3004166245062885123469) (34841003820198459506124) := rfl
  have hInt35 : (34841003820198459506124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34841003820198459506124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3004166245062885123469 : Int) * 34841003820198459506124 = (3004166245062885123469 : Int) * 34841003820198459506124 := rfl
  have hBridge38 : ((q11EdgeS003G038082P04AtanReduced - ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P04AtanReduced * ((q11EdgeS003G038082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P04AtanDown_exact : rdn q11EdgeS003G038082P04AtanRatio = q11EdgeS003G038082P04AtanDown := by
  have hBridge1 : q11EdgeS003G038082P04AtanRatio = N3.frac (3004166245062885123469) (34841003820198459506124) := rfl
  have hInt2 : 0 < (34841003820198459506124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (94805411901 : Int) * 34841003820198459506124 ≤ (3004166245062885123469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577048544540077893220 rfl
  have hInt4 : (3004166245062885123469 : Int) * 1099511627776 < ((94805411901 : Int)+1) * 34841003820198459506124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34263955275658381612903 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P04AtanRatio) = N3.frac (94805411901) 1099511627776 := root129_rdn_cert (94805411901 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94805411901 : Int) * 1099511627776 = (94805411901 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P04AtanRatio) = q11EdgeS003G038082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P04AtanUp_exact : rup q11EdgeS003G038082P04AtanRatio = q11EdgeS003G038082P04AtanUp := by
  have hBridge1 : q11EdgeS003G038082P04AtanRatio = N3.frac (3004166245062885123469) (34841003820198459506124) := rfl
  have hInt2 : 0 < (34841003820198459506124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((94805411902 : Int)-1) * 34841003820198459506124 < (3004166245062885123469 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 577048544540077893219 rfl
  have hInt4 : (3004166245062885123469 : Int) * 1099511627776 ≤ (94805411902 : Int) * 34841003820198459506124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34263955275658381612904 rfl
  have hBridge5 : (rup q11EdgeS003G038082P04AtanRatio) = N3.frac (94805411902) 1099511627776 := root129_rup_cert (94805411902 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P04AtanUp = N3.frac (47402705951) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (94805411902 : Int) * 549755813888 = (47402705951 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P04AtanRatio) = q11EdgeS003G038082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P04AtanH0 : Rat := ((991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G038082P04AtanH1 : Rat := ((818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G038082P04AtanH2 : Rat := ((135328892365954172476626685254281812019251637518376718805693890835733598677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G038082P04AtanH3 : Rat := ((15984119652302093820278724503020153131768403477815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G038082P04AtanH4 : Rat := ((13217291420629456469863727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P04AtanP1 : Rat := ((8988066125718272433801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P04AtanP2 : Rat := ((80785332680284275887052061471408411927307601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P04AtanP3 : Rat := ((726103912118544432990258209272527425660142192213407712663436621401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P04AtanP4 : Rat := ((6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P04AtanP5 : Rat := ((58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P04AtanP6 : Rat := ((527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P04AtanH6_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 6 0 = q11EdgeS003G038082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P04AtanH5_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 5 1 = q11EdgeS003G038082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8988066125718272433801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH6)) = q11EdgeS003G038082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 5 0 q11EdgeS003G038082P04AtanH6 q11EdgeS003G038082P04AtanH5 q11EdgeS003G038082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e6df8c261118df33 : q11EdgeS003G038082P04AtanH4 = N3.frac (13217291420629456469863727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanH4_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 4 2 = q11EdgeS003G038082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH4 = N3.frac (13217291420629456469863727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6df8c261118df33
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8988066125718272433801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8988066125718272433801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH5) = N3.frac (-8988066125718272433801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8988066125718272433801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13217291420629456469863727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH5)) = N3.frac (13217291420629456469863727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13217291420629456469863727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13217291420629456469863727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH5)) = q11EdgeS003G038082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 4 1 q11EdgeS003G038082P04AtanH5 q11EdgeS003G038082P04AtanH4 q11EdgeS003G038082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_894d9d90f09843fc : q11EdgeS003G038082P04AtanH3 = N3.frac (15984119652302093820278724503020153131768403477815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanH3_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 3 3 = q11EdgeS003G038082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH3 = N3.frac (15984119652302093820278724503020153131768403477815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_894d9d90f09843fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH4 = N3.frac (13217291420629456469863727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e6df8c261118df33
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8988066125718272433801 : Int) * (13217291420629456469863727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-13199765476834039994544093836994297778122070703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH4) = N3.frac (-13199765476834039994544093836994297778122070703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-13199765476834039994544093836994297778122070703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15984119652302093820278724503020153131768403477815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH4)) = N3.frac (15984119652302093820278724503020153131768403477815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15984119652302093820278724503020153131768403477815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15984119652302093820278724503020153131768403477815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH4)) = q11EdgeS003G038082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 3 2 q11EdgeS003G038082P04AtanH4 q11EdgeS003G038082P04AtanH3 q11EdgeS003G038082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cc4caf30f4d6e469 : q11EdgeS003G038082P04AtanH2 = N3.frac (135328892365954172476626685254281812019251637518376718805693890835733598677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanH2_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 2 4 = q11EdgeS003G038082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH2 = N3.frac (135328892365954172476626685254281812019251637518376718805693890835733598677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc4caf30f4d6e469
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH3 = N3.frac (15984119652302093820278724503020153131768403477815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_894d9d90f09843fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-8988066125718272433801 : Int) * (15984119652302093820278724503020153131768403477815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-143666324396284180257444460584582739892924508209188193933957332759624815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH3) = N3.frac (-143666324396284180257444460584582739892924508209188193933957332759624815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-143666324396284180257444460584582739892924508209188193933957332759624815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135328892365954172476626685254281812019251637518376718805693890835733598677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH3)) = N3.frac (135328892365954172476626685254281812019251637518376718805693890835733598677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135328892365954172476626685254281812019251637518376718805693890835733598677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135328892365954172476626685254281812019251637518376718805693890835733598677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH3)) = q11EdgeS003G038082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 2 3 q11EdgeS003G038082P04AtanH3 q11EdgeS003G038082P04AtanH2 q11EdgeS003G038082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8a1eddd718f34d87 : q11EdgeS003G038082P04AtanH1 = N3.frac (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanH1_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 1 5 = q11EdgeS003G038082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH1 = N3.frac (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a1eddd718f34d87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH2 = N3.frac (135328892365954172476626685254281812019251637518376718805693890835733598677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cc4caf30f4d6e469
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8988066125718272433801 : Int) * (135328892365954172476626685254281812019251637518376718805693890835733598677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1216345033305406813822863136621464942817949686705097099233086807019447454780268098445996983681277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH2) = N3.frac (-1216345033305406813822863136621464942817949686705097099233086807019447454780268098445996983681277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1216345033305406813822863136621464942817949686705097099233086807019447454780268098445996983681277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH2)) = N3.frac (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH2)) = q11EdgeS003G038082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 1 4 q11EdgeS003G038082P04AtanH2 q11EdgeS003G038082P04AtanH1 q11EdgeS003G038082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c6a116e333e0a394 : q11EdgeS003G038082P04AtanH0 = N3.frac (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanH0_exact : hsum (-q11EdgeS003G038082P04AtanDown ^ 2) 0 6 = q11EdgeS003G038082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge8 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (-8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P04AtanH0 = N3.frac (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6a116e333e0a394
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P04AtanH1 = N3.frac (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8a1eddd718f34d87
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-8988066125718272433801 : Int) * (818705973729634161280614767465413169293587392047196025131911758590496252061205807463502412519537929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2452861143134172881989094036270336914668489002461679616903604191568549510335183685664116421988066682872532908575587046043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH1) = N3.frac (-2452861143134172881989094036270336914668489002461679616903604191568549510335183685664116421988066682872532908575587046043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2452861143134172881989094036270336914668489002461679616903604191568549510335183685664116421988066682872532908575587046043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH1)) = N3.frac (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P04AtanDown ^ 2)) * q11EdgeS003G038082P04AtanH1)) = q11EdgeS003G038082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P04AtanDown ^ 2) 0 5 q11EdgeS003G038082P04AtanH1 q11EdgeS003G038082P04AtanH0 q11EdgeS003G038082P04AtanH1_exact hBridge33
theorem q11EdgeS003G038082P04AtanP0_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb28b6df9095b029 : q11EdgeS003G038082P04AtanP1 = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP1_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP1 = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb28b6df9095b029
  have hBridge2 : q11EdgeS003G038082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP0 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8988066125718272433801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8988066125718272433801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP0 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 0 q11EdgeS003G038082P04AtanP0 q11EdgeS003G038082P04AtanP1 q11EdgeS003G038082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a121441ef91fd45b : q11EdgeS003G038082P04AtanP2 = N3.frac (80785332680284275887052061471408411927307601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP2_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP2 = N3.frac (80785332680284275887052061471408411927307601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a121441ef91fd45b
  have hBridge2 : q11EdgeS003G038082P04AtanP1 = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb28b6df9095b029
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8988066125718272433801 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (80785332680284275887052061471408411927307601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP1 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (80785332680284275887052061471408411927307601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (80785332680284275887052061471408411927307601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (80785332680284275887052061471408411927307601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP1 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 1 q11EdgeS003G038082P04AtanP1 q11EdgeS003G038082P04AtanP2 q11EdgeS003G038082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e2f103508c98333 : q11EdgeS003G038082P04AtanP3 = N3.frac (726103912118544432990258209272527425660142192213407712663436621401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP3_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP3 = N3.frac (726103912118544432990258209272527425660142192213407712663436621401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e2f103508c98333
  have hBridge2 : q11EdgeS003G038082P04AtanP2 = N3.frac (80785332680284275887052061471408411927307601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a121441ef91fd45b
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (80785332680284275887052061471408411927307601 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (726103912118544432990258209272527425660142192213407712663436621401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP2 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (726103912118544432990258209272527425660142192213407712663436621401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (726103912118544432990258209272527425660142192213407712663436621401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (726103912118544432990258209272527425660142192213407712663436621401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP2 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 2 q11EdgeS003G038082P04AtanP2 q11EdgeS003G038082P04AtanP3 q11EdgeS003G038082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_94452d12a74891eb : q11EdgeS003G038082P04AtanP4 = N3.frac (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP4_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP4 = N3.frac (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94452d12a74891eb
  have hBridge2 : q11EdgeS003G038082P04AtanP3 = N3.frac (726103912118544432990258209272527425660142192213407712663436621401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e2f103508c98333
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (726103912118544432990258209272527425660142192213407712663436621401 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP3 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP3 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 3 q11EdgeS003G038082P04AtanP3 q11EdgeS003G038082P04AtanP4 q11EdgeS003G038082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc2a4877af305c97 : q11EdgeS003G038082P04AtanP5 = N3.frac (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP5_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP5 = N3.frac (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc2a4877af305c97
  have hBridge2 : q11EdgeS003G038082P04AtanP4 = N3.frac (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_94452d12a74891eb
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6526269976264206626616886593675036967806978060232000064484820131857449251163408872375201 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP4 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP4 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 4 q11EdgeS003G038082P04AtanP4 q11EdgeS003G038082P04AtanP5 q11EdgeS003G038082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5fe525dbf43695ec : q11EdgeS003G038082P04AtanP6 = N3.frac (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanP6_exact : (q11EdgeS003G038082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P04AtanP6 = N3.frac (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5fe525dbf43695ec
  have hBridge2 : q11EdgeS003G038082P04AtanP5 = N3.frac (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_bc2a4877af305c97
  have hBridge3 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (94805411901 : Int) * (94805411901 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8988066125718272433801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P04AtanDown ^ 2) = (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanDown) := pow_two q11EdgeS003G038082P04AtanDown
  have hBridge10 : (q11EdgeS003G038082P04AtanDown ^ 2) = N3.frac (8988066125718272433801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58658546100952509450189447941079702228912792417554814837507676060885473642617423933744979019682737617906569001 : Int) * (8988066125718272433801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P04AtanP5 * (q11EdgeS003G038082P04AtanDown ^ 2)) = N3.frac (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P04AtanP5 * (q11EdgeS003G038082P04AtanDown ^ 2)) = q11EdgeS003G038082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P04AtanDown ^ 2) 5 q11EdgeS003G038082P04AtanP5 q11EdgeS003G038082P04AtanP6 q11EdgeS003G038082P04AtanP5_exact hBridge19
def q11EdgeS003G038082P04AtanSeries : QI := ⟨((1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011 : Rat) / (5005 * 2 ^ 520)), ((1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G038082P04AtanShifted : QI := ⟨((542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211 : Rat) / (477313995361328125 * 2 ^ 520)), ((542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G038082P04AtanPositive : QI := ⟨((2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G038082P04AtanValue : QI := ⟨((340795108675 : Rat) / 274877906944), ((681590217351 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_35b62d7e3f479154 : q11EdgeS003G038082P04AtanSeries.lo = N3.frac (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1eec868b66db3b04 : q11EdgeS003G038082P04AtanSeries.hi = N3.frac (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanSeries_exact : atser q11EdgeS003G038082P04AtanRatio = q11EdgeS003G038082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P04AtanRatio q11EdgeS003G038082P04AtanDown q11EdgeS003G038082P04AtanUp q11EdgeS003G038082P04AtanH0 q11EdgeS003G038082P04AtanP6 q11EdgeS003G038082P04AtanSeries
    q11EdgeS003G038082P04AtanDown_exact q11EdgeS003G038082P04AtanUp_exact q11EdgeS003G038082P04AtanH0_exact q11EdgeS003G038082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04AtanDown = N3.frac (94805411901) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P04AtanUp = N3.frac (47402705951) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P04AtanH0 = N3.frac (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c6a116e333e0a394
  have hBridge7 : q11EdgeS003G038082P04AtanP6 = N3.frac (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5fe525dbf43695ec
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (94805411901 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94805411901 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (94805411901 : Int) * (991713341920325634135539787184889234702268241236789372822900248076580784966148676246749344590864998419950188300932197903717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (94019791868473722068268875587037305139009203709444650165254513144335324310417633593178966326238742497087091777772388364535138923936017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) = N3.frac (94019791868473722068268875587037305139009203709444650165254513144335324310417633593178966326238742497087091777772388364535138923936017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (94805411901 : Int) * (527226891193854897094149469878775494681945971275062842411590318120980707977061738206066944280466115683700429284543439639973811202801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) = N3.frac (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat)) = N3.frac (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((94019791868473722068268875587037305139009203709444650165254513144335324310417633593178966326238742497087091777772388364535138923936017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) - ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat))) = N3.frac (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((94019791868473722068268875587037305139009203709444650165254513144335324310417633593178966326238742497087091777772388364535138923936017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49983962584917123159036808469118103310826922794959846944490672285923200369839934550333205469690006165666735430211663527795048315934357049934701 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1477618401279707987401443142113383174829013037095740315562183070935709334346717848483854991446950984859147231873762228494249219072035152747403753617486408492781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) + ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat))) = N3.frac (1477618401279707987401443142113383174829013037095740315562183070935709334346717848483854991446950984859147231873762228494249219072035152747403753617486408492781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((47402705951 : Int) * 1099511627776 - (94805411901 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082P04AtanUp - q11EdgeS003G038082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1477618401279707987401443142113383174829013037095740315562183070935709334346717848483854991446950984859147231873762228494249219072035152747403753617486408492781 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) + ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P04AtanUp - q11EdgeS003G038082P04AtanDown)) = N3.frac (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P04AtanSeries.lo = N3.frac (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b62d7e3f479154
  have hBridge52 : q11EdgeS003G038082P04AtanSeries.hi = N3.frac (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eec868b66db3b04
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) - ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat))) = q11EdgeS003G038082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanH0) + ((q11EdgeS003G038082P04AtanDown * q11EdgeS003G038082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P04AtanUp - q11EdgeS003G038082P04AtanDown)) = q11EdgeS003G038082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0f93d05126759f4c : q11EdgeS003G038082P04AtanShifted.lo = N3.frac (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_70d6f30060ada1b7 : q11EdgeS003G038082P04AtanShifted.hi = N3.frac (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanShifted_exact : atanS q11EdgeS003G038082P04AtanReduced = q11EdgeS003G038082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P04AtanReduced q11EdgeS003G038082P04AtanRatio q11EdgeS003G038082P04AtanIndex q11EdgeS003G038082P04AtanSeries q11EdgeS003G038082P04AtanShifted
    q11EdgeS003G038082P04AtanIndex_exact q11EdgeS003G038082P04AtanRatio_exact q11EdgeS003G038082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P04AtanSeries.lo = N3.frac (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_35b62d7e3f479154
  have hBridge9 : q11EdgeS003G038082P04AtanSeries.hi = N3.frac (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1eec868b66db3b04
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1477618401279669499750252755928550716486491816156190978831630951853562076529057687619570214697347228290935570569014665107967956091118750560200484162557958773011 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P04AtanSeries.lo) = N3.frac (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1477618401295332338895774683231448068964127834456012049266221251545759414929642834036647918375653116904980009189417162284511859219626869865678591485444390823661 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P04AtanSeries.hi) = N3.frac (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P04AtanShifted.lo = N3.frac (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f93d05126759f4c
  have hBridge21 : q11EdgeS003G038082P04AtanShifted.hi = N3.frac (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70d6f30060ada1b7
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P04AtanSeries.lo) = q11EdgeS003G038082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P04AtanSeries.hi) = q11EdgeS003G038082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_9fba15ed0432d050 : q11EdgeS003G038082P04AtanPositive.lo = N3.frac (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5dba5637d6cc9bd : q11EdgeS003G038082P04AtanPositive.hi = N3.frac (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P04AtanPositive_exact : atanP q11EdgeS003G038082P04AtanMagnitude = q11EdgeS003G038082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P04AtanMagnitude q11EdgeS003G038082P04AtanReduced q11EdgeS003G038082P04AtanShifted q11EdgeS003G038082P04AtanPositive
    q11EdgeS003G038082P04AtanReduced_exact q11EdgeS003G038082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04AtanMagnitude = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (8021167590337114876531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5264834131487114876530 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P04AtanShifted.lo = N3.frac (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f93d05126759f4c
  have hBridge24 : q11EdgeS003G038082P04AtanShifted.hi = N3.frac (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_70d6f30060ada1b7
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (542273054811184425249002057399528575926532683731123806167297239723898320454542270462958925431113030822440348208603631103609111311232302309476224861292783324910970675240767837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P04AtanShifted.hi) = N3.frac (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (542273054809690700504216725712378473873737232395290881945588577369484850951654121580064280950292264644793916321748212209393978486618494535890533135292473013313915906526146211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P04AtanShifted.lo) = N3.frac (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P04AtanPositive.lo = N3.frac (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fba15ed0432d050
  have hBridge46 : q11EdgeS003G038082P04AtanPositive.hi = N3.frac (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5dba5637d6cc9bd
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P04AtanShifted.hi) = q11EdgeS003G038082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P04AtanShifted.lo) = q11EdgeS003G038082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P04AtanValue_exact : atanI q11EdgeS003G038082P04AtanArgument = q11EdgeS003G038082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P04AtanArgument q11EdgeS003G038082P04AtanMagnitude q11EdgeS003G038082P04AtanPositive q11EdgeS003G038082P04AtanValue
    q11EdgeS003G038082P04AtanMagnitude_exact q11EdgeS003G038082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04AtanArgument = N3.frac (8021167590337114876531) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (8021167590337114876531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8021167590337114876531 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P04AtanPositive.lo = N3.frac (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9fba15ed0432d050
  have hBridge10 : q11EdgeS003G038082P04AtanPositive.hi = N3.frac (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5dba5637d6cc9bd
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1363180434700 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1554574890510995475769428758927071621559914485713279879011919419660617928130118354940833720718987357633406604153870858139143767409670230035986951232375787030328577462766665728 rfl
  have hInt13 : (2031212831684426344747994456807737919287848740039090255820234129906392474454869024271330624313318897120523743568935601608638579295404597180201972025219988246587353739442122403 : Int) * 1099511627776 < ((1363180434700 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 83757108741023530172172684335141754124514858331274048124467910071497036970421259778242960490127673020612181251972957400969469491545409187203976826106900969671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P04AtanPositive.lo) = N3.frac (1363180434700) 1099511627776 := root129_rdn_cert (1363180434700 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1363180434702 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1558610625854012097529787564565202127693072970910808844056695660256497730889404132546130788376105689074090001106995347610515866245883905333431783736483605379257458715938258943 rfl
  have hInt17 : (2031212831685920069500971448491148116370352198591234246920364938981028713593439109802885843619642361371765558861836595656123806047047624031488229935726376754300363148449157469 : Int) * 1099511627776 ≤ (1363180434702 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79721373398006908411813878697011247991356373133745083079691669475617234211135482172945892833009341579928784298848467929597370655331733889759144321999082620742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G038082P04AtanPositive.hi) = N3.frac (1363180434702) 1099511627776 := root129_rup_cert (1363180434702 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P04AtanValue.lo = N3.frac (340795108675) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G038082P04AtanValue.hi = N3.frac (681590217351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1363180434700 : Int) * 274877906944 = (340795108675 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P04AtanPositive.lo) = q11EdgeS003G038082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1363180434702 : Int) * 549755813888 = (681590217351 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P04AtanPositive.hi) = q11EdgeS003G038082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P04 : EV := ⟨⟨((-169796021765 : Rat) / 1099511627776), ((-42449005439 : Rat) / 274877906944)⟩, ⟨((519102579543 : Rat) / 1099511627776), ((1038205159095 : Rat) / 2199023255552)⟩, ⟨((340795108675 : Rat) / 274877906944), ((681590217351 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G038082P04AtU_exact : edge q11EdgeS003G038082P04U q11EdgeS003G038082Y = q11EdgeS003G038082P04 := by
  refine q11Edge082_exact q11EdgeS003G038082P04U q11EdgeS003G038082Y q11EdgeS003G038082P04LogArgument q11EdgeS003G038082P04AtanArgument q11EdgeS003G038082P04LogValue q11EdgeS003G038082P04AtanValue q11EdgeS003G038082P04
    q11EdgeS003G038082P04LogArgument_exact q11EdgeS003G038082P04AtanArgument_exact q11EdgeS003G038082P04LogValue_exact q11EdgeS003G038082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P04U = N3.frac (8021167590337114876531) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (8021167590337114876531 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8021167590337114876531 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P04LogValue.lo = N3.frac (519102579543) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G038082P04LogValue.hi = N3.frac (1038205159095) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (519102579543 : Int) * (1099511627776 : Int) = (519102579543 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) = N3.frac (519102579543) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1038205159095 : Int) * (2199023255552 : Int) = (1038205159095 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) = N3.frac (1038205159095) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P04AtanValue.lo = N3.frac (340795108675) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G038082P04AtanValue.hi = N3.frac (681590217351) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((519102579543 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-580409048233 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) - (1 : Rat)) = N3.frac (-580409048233) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8021167590337114876531 : Int) * (-580409048233 : Int) * (5816140973055933452030543134720000 : Int) = (-4655558246824950893102543018719723 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) - (1 : Rat))) = N3.frac (-4655558246824950893102543018719723) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (340795108675 : Int) * (2271930067599974004699430912 : Int) = (1467726501020819360193359375 : Int) * 1057949879951762969 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.lo) = N3.frac (1467726501020819360193359375) (2271930067599974004699430912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2271930067599974004699430912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4655558246824950893102543018719723 : Int) * 2271930067599974004699430912 + (1467726501020819360193359375 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (-898178404211653331007543018719723 : Int) * 5816140973055933452030543134720000 * 2271930067599974004699430912 := rfl
  have hBridge57 : ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.lo)) = N3.frac (-898178404211653331007543018719723) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1038205159095 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1160818096457 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1160818096457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8021167590337114876531 : Int) * (-1160818096457 : Int) * (11632281946111866904061086269440000 : Int) = (-9311116493577711277892052003550667 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) - (1 : Rat))) = N3.frac (-9311116493577711277892052003550667) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (681590217351 : Int) * (4543860135199948009398861824 : Int) = (2935453002045945491416171875 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.hi) = N3.frac (2935453002045945491416171875) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-9311116493577711277892052003550667 : Int) * 4543860135199948009398861824 + (2935453002045945491416171875 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-1796356808340090819866652003550667 : Int) * 11632281946111866904061086269440000 * 4543860135199948009398861824 := rfl
  have hBridge77 : ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.hi)) = N3.frac (-1796356808340090819866652003550667) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-169796021765 : Int) * 5816140973055933452030543134720000 ≤ (-898178404211653331007543018719723 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1308506979053526900820971934973952 rfl
  have hInt80 : (-898178404211653331007543018719723 : Int) * 1099511627776 < ((-169796021765 : Int)+1) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4507633994002406551209571199746047 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.lo))) = N3.frac (-169796021765) 1099511627776 := root129_rdn_cert (-169796021765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-169796021756 : Int)-1) * 11632281946111866904061086269440000 < (-1796356808340090819866652003550667 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1055544446587492179562599345553407 rfl
  have hInt84 : (-1796356808340090819866652003550667 : Int) * 1099511627776 ≤ (-169796021756 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10576737499524374724498486923886592 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.hi))) = N3.frac (-169796021756) 1099511627776 := root129_rup_cert (-169796021756 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P04.g.lo = N3.frac (-169796021765) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-169796021765 : Int) * 1099511627776 = (-169796021765 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.lo))) = q11EdgeS003G038082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P04.g.hi = N3.frac (-42449005439) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-169796021756 : Int) * 274877906944 = (-42449005439 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P04AtanValue.hi))) = q11EdgeS003G038082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P04.l.lo = N3.frac (519102579543) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (519102579543 : Int) * 1099511627776 = (519102579543 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.lo) = q11EdgeS003G038082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P04.l.hi = N3.frac (1038205159095) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1038205159095 : Int) * 2199023255552 = (1038205159095 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P04LogValue.hi) = q11EdgeS003G038082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P04.a.lo = N3.frac (340795108675) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (340795108675 : Int) * 274877906944 = (340795108675 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G038082P04AtanValue.lo = q11EdgeS003G038082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P04.a.hi = N3.frac (681590217351) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (681590217351 : Int) * 549755813888 = (681590217351 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G038082P04AtanValue.hi = q11EdgeS003G038082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P04_exact : edge (q11EdgeS003G038082X - pinnedEdge 4) q11EdgeS003G038082Y = q11EdgeS003G038082P04 := by
  rw [q11EdgeS003G038082P04U_exact]
  exact q11EdgeS003G038082P04AtU_exact

end Li2Lean.P0.Q11Data
end
