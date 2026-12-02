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
def q11EdgeS003G038082F01U : Rat := ((19923103739794448277781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082F01LogArgument : Rat := ((404527436762987535671955151512387196938283961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082F01AtanArgument : Rat := ((19923103739794448277781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082F01U_exact : q11EdgeS003G038082X + frequencyEdge 1 = q11EdgeS003G038082F01U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 2 + (3 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (19923103739794448277781 : Int) * 5289749399758814845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G038082X + frequencyEdge 1) = N3.frac (19923103739794448277781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082F01U = N3.frac (19923103739794448277781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19923103739794448277781 : Int) * 5289749399758814845000 = (19923103739794448277781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X + frequencyEdge 1) = q11EdgeS003G038082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082F01LogArgument_exact : q11EdgeS003G038082F01U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082F01LogArgument := by
  have hBridge1 : q11EdgeS003G038082F01U = N3.frac (19923103739794448277781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19923103739794448277781 : Int) * (19923103739794448277781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (396930062626611531028632651512387196938283961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082F01U * q11EdgeS003G038082F01U) = N3.frac (396930062626611531028632651512387196938283961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01U ^ 2) = (q11EdgeS003G038082F01U * q11EdgeS003G038082F01U) := pow_two q11EdgeS003G038082F01U
  have hBridge8 : (q11EdgeS003G038082F01U ^ 2) = N3.frac (396930062626611531028632651512387196938283961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((396930062626611531028632651512387196938283961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082F01U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082F01LogArgument = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 = (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082F01U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082F01AtanArgument_exact : q11EdgeS003G038082F01U / q11EdgeS003G038082Y = q11EdgeS003G038082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G038082F01U = N3.frac (19923103739794448277781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19923103739794448277781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (19923103739794448277781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082F01U / q11EdgeS003G038082Y) = N3.frac (19923103739794448277781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082F01AtanArgument = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19923103739794448277781 : Int) * 2756333458850000000000 = (19923103739794448277781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082F01U / q11EdgeS003G038082Y) = q11EdgeS003G038082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082F01LogK : Int := 4
def q11EdgeS003G038082F01LogDown : Rat := ((248369143299 : Rat) / 274877906944)
def q11EdgeS003G038082F01LogUp : Rat := ((993476573197 : Rat) / 1099511627776)
def q11EdgeS003G038082F01LogY : Rat := ((-26508763645 : Rat) / 523247050243)
theorem q11EdgeS003G038082F01LogK_exact : logRed q11EdgeS003G038082F01LogArgument = q11EdgeS003G038082F01LogK := by
  have hBridge1 : q11EdgeS003G038082F01LogArgument = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (5423625706670050303708079285179040848821641 : Int) * 404527436762987535671955151512387196938283961 + (-78409285653629050802114335902884544894144300 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082F01LogArgument.num = (404527436762987535671955151512387196938283961 : Int) ∧ q11EdgeS003G038082F01LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (5423625706670050303708079285179040848821641) (-78409285653629050802114335902884544894144300) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 404527436762987535671955151512387196938283961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (404527436762987535671955151512387196938283961 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 404527436762987535671955151512387196938283961 = 148 := N3.log2 hInt5 hInt6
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
  have hInt21 : (404527436762987535671955151512387196938283961 : Int) * 1 * (447703179395979871074525700463877984400000000 : Int) = (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082F01LogArgument / pow2z (4 : Int)) = N3.frac (404527436762987535671955151512387196938283961) (447703179395979871074525700463877984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (447703179395979871074525700463877984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447703179395979871074525700463877984399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (404527436762987535671955151512387196938283961 : Int) * 3 ≤ (4 : Int) * 447703179395979871074525700463877984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577230407294956877282237347318350346785148117 rfl
  have hBridge42 : (q11EdgeS003G038082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (447703179395979871074525700463877984400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447703179395979871074525700463877984399999999 rfl
  have hInt45 : (2 : Int) * 447703179395979871074525700463877984400000000 ≤ (404527436762987535671955151512387196938283961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318175951497002864866814053609405622014851883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G038082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 404527436762987535671955151512387196938283961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G038082F01LogDown_exact : rdn (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK) = q11EdgeS003G038082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogArgument = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (447703179395979871074525700463877984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404527436762987535671955151512387196938283961 : Int) * 1 * (447703179395979871074525700463877984400000000 : Int) = (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK) = N3.frac (404527436762987535671955151512387196938283961) (447703179395979871074525700463877984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (447703179395979871074525700463877984400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (993476573196 : Int) * 447703179395979871074525700463877984400000000 ≤ (404527436762987535671955151512387196938283961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53214201756599363968507610414935228822900736 rfl
  have hInt18 : (404527436762987535671955151512387196938283961 : Int) * 1099511627776 < ((993476573196 : Int)+1) * 447703179395979871074525700463877984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 394488977639380507106018090048942755577099263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK)) = N3.frac (993476573196) 1099511627776 := root129_rdn_cert (993476573196 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F01LogDown = N3.frac (248369143299) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993476573196 : Int) * 274877906944 = (248369143299 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK)) = q11EdgeS003G038082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F01LogUp_exact : rup (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK) = q11EdgeS003G038082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G038082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogArgument = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (447703179395979871074525700463877984400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404527436762987535671955151512387196938283961 : Int) * 1 * (447703179395979871074525700463877984400000000 : Int) = (404527436762987535671955151512387196938283961 : Int) * 27981448712248741942157856278992374025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK) = N3.frac (404527436762987535671955151512387196938283961) (447703179395979871074525700463877984400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (447703179395979871074525700463877984400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((993476573197 : Int)-1) * 447703179395979871074525700463877984400000000 < (404527436762987535671955151512387196938283961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53214201756599363968507610414935228822900735 rfl
  have hInt18 : (404527436762987535671955151512387196938283961 : Int) * 1099511627776 ≤ (993476573197 : Int) * 447703179395979871074525700463877984400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 394488977639380507106018090048942755577099264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK)) = N3.frac (993476573197) 1099511627776 := root129_rup_cert (993476573197 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F01LogUp = N3.frac (993476573197) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (993476573197 : Int) * 1099511627776 = (993476573197 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082F01LogArgument / pow2z q11EdgeS003G038082F01LogK)) = q11EdgeS003G038082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F01LogY_exact : logCoordinate q11EdgeS003G038082F01LogDown = q11EdgeS003G038082F01LogY := by
  have hBridge1 : q11EdgeS003G038082F01LogDown = N3.frac (248369143299) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((248369143299 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-26508763645 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082F01LogDown - (1 : Rat)) = N3.frac (-26508763645) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((248369143299 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (523247050243 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082F01LogDown + (1 : Rat)) = N3.frac (523247050243) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-26508763645 : Int) * 274877906944 * (523247050243 : Int) = (-26508763645 : Int) * 274877906944 * (523247050243 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082F01LogDown - (1 : Rat)) / (q11EdgeS003G038082F01LogDown + (1 : Rat))) = N3.frac (-26508763645) (523247050243) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082F01LogDown = ((q11EdgeS003G038082F01LogDown - (1 : Rat)) / (q11EdgeS003G038082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082F01LogDown = N3.frac (-26508763645) (523247050243) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt23 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-26508763645 : Int) * 523247050243 = (-26508763645 : Int) * 523247050243 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082F01LogDown = q11EdgeS003G038082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082F01LogH0 : Rat := ((152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476 : Rat) / 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651)
def q11EdgeS003G038082F01LogH1 : Rat := ((185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513 : Rat) / 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299)
def q11EdgeS003G038082F01LogH2 : Rat := ((2035508812116616187427306197590611559023600495695163501037423305289737376 : Rat) / 10158882361205243916422192171906073150340170482009484483538848295542351255)
def q11EdgeS003G038082F01LogH3 : Rat := ((7435844079071573744556072342776924740343249642399 : Rat) / 51946990179673054206352414752950883894662239789893)
def q11EdgeS003G038082F01LogH4 : Rat := ((3017986662417884493123764 : Rat) / 27104960083212056069545851)
def q11EdgeS003G038082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F01LogP1 : Rat := ((702714549986473686025 : Rat) / 273787475588000566359049)
def q11EdgeS003G038082F01LogP2 : Rat := ((493807738762692224723981288669750280300625 : Rat) / 74959581788850006069772604261112386572384184401)
def q11EdgeS003G038082F01LogP3 : Rat := ((347005882924463424967622432428075838211255409217559488861265625 : Rat) / 20522994669101502861458974084658733637050849458605019158664339990994649)
def q11EdgeS003G038082F01LogP4 : Rat := ((243846082861923289143973178679084804784219774430626425269380467372765755940375390625 : Rat) / 5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801)
def q11EdgeS003G038082F01LogP5 : Rat := ((171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625 : Rat) / 1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249)
def q11EdgeS003G038082F01LogP6 : Rat := ((120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625 : Rat) / 421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201)
theorem q11EdgeS003G038082F01LogH6_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 6 0 = q11EdgeS003G038082F01LogH6 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082F01LogH5_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 5 1 = q11EdgeS003G038082F01LogH5 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 273787475588000566359049 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH6)) = q11EdgeS003G038082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 5 0 q11EdgeS003G038082F01LogH6 q11EdgeS003G038082F01LogH5 q11EdgeS003G038082F01LogH6_exact hBridge32
theorem q11EdgeS003G038082F01LogH4_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 4 2 = q11EdgeS003G038082F01LogH4 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH4 = N3.frac (3017986662417884493123764) (27104960083212056069545851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3011662231468006229949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (1 : Int) * (3011662231468006229949539 : Int) = (702714549986473686025 : Int) * 273787475588000566359049 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH5) = N3.frac (702714549986473686025) (3011662231468006229949539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3011662231468006229949539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (27104960083212056069545851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3011662231468006229949539 + (702714549986473686025 : Int) * 9) * (27104960083212056069545851 : Int) = (3017986662417884493123764 : Int) * 9 * 3011662231468006229949539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH5)) = N3.frac (3017986662417884493123764) (27104960083212056069545851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (27104960083212056069545851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (27104960083212056069545851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3017986662417884493123764 : Int) * 27104960083212056069545851 = (3017986662417884493123764 : Int) * 27104960083212056069545851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH5)) = q11EdgeS003G038082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 4 1 q11EdgeS003G038082F01LogH5 q11EdgeS003G038082F01LogH4 q11EdgeS003G038082F01LogH5_exact hBridge32
theorem q11EdgeS003G038082F01LogH3_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 3 3 = q11EdgeS003G038082F01LogH3 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH3 = N3.frac (7435844079071573744556072342776924740343249642399) (51946990179673054206352414752950883894662239789893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH4 = N3.frac (3017986662417884493123764) (27104960083212056069545851) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (27104960083212056069545851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7420998597096150600907487821850126270666034255699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (3017986662417884493123764 : Int) * (7420998597096150600907487821850126270666034255699 : Int) = (2120783139346163378369217275256924239602198100 : Int) * 273787475588000566359049 * 27104960083212056069545851 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH4) = N3.frac (2120783139346163378369217275256924239602198100) (7420998597096150600907487821850126270666034255699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7420998597096150600907487821850126270666034255699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51946990179673054206352414752950883894662239789893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7420998597096150600907487821850126270666034255699 + (2120783139346163378369217275256924239602198100 : Int) * 7) * (51946990179673054206352414752950883894662239789893 : Int) = (7435844079071573744556072342776924740343249642399 : Int) * 7 * 7420998597096150600907487821850126270666034255699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH4)) = N3.frac (7435844079071573744556072342776924740343249642399) (51946990179673054206352414752950883894662239789893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51946990179673054206352414752950883894662239789893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51946990179673054206352414752950883894662239789893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7435844079071573744556072342776924740343249642399 : Int) * 51946990179673054206352414752950883894662239789893 = (7435844079071573744556072342776924740343249642399 : Int) * 51946990179673054206352414752950883894662239789893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH4)) = q11EdgeS003G038082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 3 2 q11EdgeS003G038082F01LogH4 q11EdgeS003G038082F01LogH3 q11EdgeS003G038082F01LogH4_exact hBridge32
theorem q11EdgeS003G038082F01LogH2_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 2 4 = q11EdgeS003G038082F01LogH2 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH2 = N3.frac (2035508812116616187427306197590611559023600495695163501037423305289737376) (10158882361205243916422192171906073150340170482009484483538848295542351255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH3 = N3.frac (7435844079071573744556072342776924740343249642399) (51946990179673054206352414752950883894662239789893) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51946990179673054206352414752950883894662239789893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2031776472241048783284438434381214630068034096401896896707769659108470251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (7435844079071573744556072342776924740343249642399 : Int) * (2031776472241048783284438434381214630068034096401896896707769659108470251 : Int) = (746467975113480828573552641879385791113279858653320865930729236253425 : Int) * 273787475588000566359049 * 51946990179673054206352414752950883894662239789893 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH3) = N3.frac (746467975113480828573552641879385791113279858653320865930729236253425) (2031776472241048783284438434381214630068034096401896896707769659108470251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2031776472241048783284438434381214630068034096401896896707769659108470251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10158882361205243916422192171906073150340170482009484483538848295542351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2031776472241048783284438434381214630068034096401896896707769659108470251 + (746467975113480828573552641879385791113279858653320865930729236253425 : Int) * 5) * (10158882361205243916422192171906073150340170482009484483538848295542351255 : Int) = (2035508812116616187427306197590611559023600495695163501037423305289737376 : Int) * 5 * 2031776472241048783284438434381214630068034096401896896707769659108470251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH3)) = N3.frac (2035508812116616187427306197590611559023600495695163501037423305289737376) (10158882361205243916422192171906073150340170482009484483538848295542351255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10158882361205243916422192171906073150340170482009484483538848295542351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10158882361205243916422192171906073150340170482009484483538848295542351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2035508812116616187427306197590611559023600495695163501037423305289737376 : Int) * 10158882361205243916422192171906073150340170482009484483538848295542351255 = (2035508812116616187427306197590611559023600495695163501037423305289737376 : Int) * 10158882361205243916422192171906073150340170482009484483538848295542351255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH3)) = q11EdgeS003G038082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 2 3 q11EdgeS003G038082F01LogH3 q11EdgeS003G038082F01LogH2 q11EdgeS003G038082F01LogH3_exact hBridge32
theorem q11EdgeS003G038082F01LogH1_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 1 5 = q11EdgeS003G038082F01LogH1 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH1 = N3.frac (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513) (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH2 = N3.frac (2035508812116616187427306197590611559023600495695163501037423305289737376) (10158882361205243916422192171906073150340170482009484483538848295542351255) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10158882361205243916422192171906073150340170482009484483538848295542351255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (2035508812116616187427306197590611559023600495695163501037423305289737376 : Int) * (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) = (286076331780005912075825299497277698961398772250517258413639806746439598788337906781386274080 : Int) * 273787475588000566359049 * 10158882361205243916422192171906073150340170482009484483538848295542351255 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH2) = N3.frac (286076331780005912075825299497277698961398772250517258413639806746439598788337906781386274080) (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 + (286076331780005912075825299497277698961398772250517258413639806746439598788337906781386274080 : Int) * 3) * (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) = (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513 : Int) * 3 * 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH2)) = N3.frac (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513) (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513 : Int) * 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 = (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513 : Int) * 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH2)) = q11EdgeS003G038082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 1 4 q11EdgeS003G038082F01LogH2 q11EdgeS003G038082F01LogH1 q11EdgeS003G038082F01LogH2_exact hBridge32
theorem q11EdgeS003G038082F01LogH0_exact : hsum (q11EdgeS003G038082F01LogY ^ 2) 0 6 = q11EdgeS003G038082F01LogH0 := by
  have hBridge1 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt2 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge6 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge8 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F01LogH0 = N3.frac (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476) (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F01LogH1 = N3.frac (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513) (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299) := rfl
  have hInt19 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (702714549986473686025 : Int) * (185711060096436690618741121742405079031357575819386295746036166761991638316568930011914453324513 : Int) * (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) = (130501864023178479544143392475690371597303404610398090650314832281804819170062335201109407914360201377642154598030825 : Int) * 273787475588000566359049 * 556274951293970054119995889328723403997188531141407335462867580865735596153341776315399201151299 := rfl
  have hBridge23 : ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH1) = N3.frac (130501864023178479544143392475690371597303404610398090650314832281804819170062335201109407914360201377642154598030825) (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 + (130501864023178479544143392475690371597303404610398090650314832281804819170062335201109407914360201377642154598030825 : Int) * 1) * (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) = (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476 : Int) * 1 * 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH1)) = N3.frac (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476) (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476 : Int) * 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 = (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476 : Int) * 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F01LogY ^ 2) * q11EdgeS003G038082F01LogH1)) = q11EdgeS003G038082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 0 5 q11EdgeS003G038082F01LogH1 q11EdgeS003G038082F01LogH0 q11EdgeS003G038082F01LogH1_exact hBridge32
theorem q11EdgeS003G038082F01LogP0_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F01LogP0 := by
  have hBridge1 : q11EdgeS003G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082F01LogP1_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F01LogP1 := by
  have hBridge1 : q11EdgeS003G038082F01LogP1 = N3.frac (702714549986473686025) (273787475588000566359049) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (702714549986473686025 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 1 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP0 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (702714549986473686025 : Int) * 273787475588000566359049 = (702714549986473686025 : Int) * 273787475588000566359049 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP0 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 0 q11EdgeS003G038082F01LogP0 q11EdgeS003G038082F01LogP1 q11EdgeS003G038082F01LogP0_exact hBridge19
theorem q11EdgeS003G038082F01LogP2_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F01LogP2 := by
  have hBridge1 : q11EdgeS003G038082F01LogP2 = N3.frac (493807738762692224723981288669750280300625) (74959581788850006069772604261112386572384184401) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP1 = N3.frac (702714549986473686025) (273787475588000566359049) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74959581788850006069772604261112386572384184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (702714549986473686025 : Int) * (702714549986473686025 : Int) * (74959581788850006069772604261112386572384184401 : Int) = (493807738762692224723981288669750280300625 : Int) * 273787475588000566359049 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP1 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (493807738762692224723981288669750280300625) (74959581788850006069772604261112386572384184401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74959581788850006069772604261112386572384184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74959581788850006069772604261112386572384184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (493807738762692224723981288669750280300625 : Int) * 74959581788850006069772604261112386572384184401 = (493807738762692224723981288669750280300625 : Int) * 74959581788850006069772604261112386572384184401 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP1 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 1 q11EdgeS003G038082F01LogP1 q11EdgeS003G038082F01LogP2 q11EdgeS003G038082F01LogP1_exact hBridge19
theorem q11EdgeS003G038082F01LogP3_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F01LogP3 := by
  have hBridge1 : q11EdgeS003G038082F01LogP3 = N3.frac (347005882924463424967622432428075838211255409217559488861265625) (20522994669101502861458974084658733637050849458605019158664339990994649) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP2 = N3.frac (493807738762692224723981288669750280300625) (74959581788850006069772604261112386572384184401) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (74959581788850006069772604261112386572384184401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20522994669101502861458974084658733637050849458605019158664339990994649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (493807738762692224723981288669750280300625 : Int) * (702714549986473686025 : Int) * (20522994669101502861458974084658733637050849458605019158664339990994649 : Int) = (347005882924463424967622432428075838211255409217559488861265625 : Int) * 74959581788850006069772604261112386572384184401 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP2 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (347005882924463424967622432428075838211255409217559488861265625) (20522994669101502861458974084658733637050849458605019158664339990994649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20522994669101502861458974084658733637050849458605019158664339990994649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20522994669101502861458974084658733637050849458605019158664339990994649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (347005882924463424967622432428075838211255409217559488861265625 : Int) * 20522994669101502861458974084658733637050849458605019158664339990994649 = (347005882924463424967622432428075838211255409217559488861265625 : Int) * 20522994669101502861458974084658733637050849458605019158664339990994649 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP2 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 2 q11EdgeS003G038082F01LogP2 q11EdgeS003G038082F01LogP3 q11EdgeS003G038082F01LogP2_exact hBridge19
theorem q11EdgeS003G038082F01LogP4_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F01LogP4 := by
  have hBridge1 : q11EdgeS003G038082F01LogP4 = N3.frac (243846082861923289143973178679084804784219774430626425269380467372765755940375390625) (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP3 = N3.frac (347005882924463424967622432428075838211255409217559488861265625) (20522994669101502861458974084658733637050849458605019158664339990994649) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (20522994669101502861458974084658733637050849458605019158664339990994649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (347005882924463424967622432428075838211255409217559488861265625 : Int) * (702714549986473686025 : Int) * (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 : Int) = (243846082861923289143973178679084804784219774430626425269380467372765755940375390625 : Int) * 20522994669101502861458974084658733637050849458605019158664339990994649 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP3 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (243846082861923289143973178679084804784219774430626425269380467372765755940375390625) (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243846082861923289143973178679084804784219774430626425269380467372765755940375390625 : Int) * 5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 = (243846082861923289143973178679084804784219774430626425269380467372765755940375390625 : Int) * 5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP3 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 3 q11EdgeS003G038082F01LogP3 q11EdgeS003G038082F01LogP4 q11EdgeS003G038082F01LogP3_exact hBridge19
theorem q11EdgeS003G038082F01LogP5_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F01LogP5 := by
  have hBridge1 : q11EdgeS003G038082F01LogP5 = N3.frac (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625) (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP4 = N3.frac (243846082861923289143973178679084804784219774430626425269380467372765755940375390625) (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243846082861923289143973178679084804784219774430626425269380467372765755940375390625 : Int) * (702714549986473686025 : Int) * (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 : Int) = (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625 : Int) * 5618938901959293475959554437663872767648369001428356923867349301674096930841836124397971728801 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP4 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625) (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625 : Int) * 1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 = (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625 : Int) * 1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP4 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 4 q11EdgeS003G038082F01LogP4 q11EdgeS003G038082F01LogP5 q11EdgeS003G038082F01LogP4_exact hBridge19
theorem q11EdgeS003G038082F01LogP6_exact : (q11EdgeS003G038082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F01LogP6 := by
  have hBridge1 : q11EdgeS003G038082F01LogP6 = N3.frac (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625) (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201) := rfl
  have hBridge2 : q11EdgeS003G038082F01LogP5 = N3.frac (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625) (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249) := rfl
  have hBridge3 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hInt4 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge8 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge10 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge9.trans hBridge8
  have hInt11 : (1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (171354190384280797586962756486216582811988769054956215856928994024517256285634446475143354837042978515625 : Int) * (702714549986473686025 : Int) * (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 : Int) = (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625 : Int) * 1538395097450646770255897078246944389479679603187344550752516721526234695062157579153351901296894771890953852620270249 * 273787475588000566359049 := rfl
  have hBridge15 : (q11EdgeS003G038082F01LogP5 * (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625) (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625 : Int) * 421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 = (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625 : Int) * 421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 := rfl
  have hBridge19 : (q11EdgeS003G038082F01LogP5 * (q11EdgeS003G038082F01LogY ^ 2)) = q11EdgeS003G038082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01LogY ^ 2) 5 q11EdgeS003G038082F01LogP5 q11EdgeS003G038082F01LogP6 q11EdgeS003G038082F01LogP5_exact hBridge19
def q11EdgeS003G038082F01LogPositive : QI := ⟨((1468495535609 : Rat) / 549755813888), ((734247767805 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082F01LogPositive_exact : logPos q11EdgeS003G038082F01LogArgument q11EdgeS003G038082F01LogK = q11EdgeS003G038082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082F01LogArgument q11EdgeS003G038082F01LogK q11EdgeS003G038082F01LogDown q11EdgeS003G038082F01LogUp q11EdgeS003G038082F01LogY q11EdgeS003G038082F01LogH0 q11EdgeS003G038082F01LogP6 q11EdgeS003G038082F01LogPositive
    q11EdgeS003G038082F01LogDown_exact q11EdgeS003G038082F01LogUp_exact q11EdgeS003G038082F01LogY_exact q11EdgeS003G038082F01LogH0_exact q11EdgeS003G038082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01LogDown = N3.frac (248369143299) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G038082F01LogUp = N3.frac (993476573197) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082F01LogY = N3.frac (-26508763645) (523247050243) := rfl
  have hBridge7 : q11EdgeS003G038082F01LogH0 = N3.frac (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476) (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651) := rfl
  have hBridge8 : q11EdgeS003G038082F01LogP6 = N3.frac (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625) (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (248369143299 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248369143298 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (523247050243 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 523247050242 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-26508763645 : Int) * 1 < (0 : Int) * 523247050243 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26508763644 rfl
  have hBridge16 : q11EdgeS003G038082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082F01LogY) = N3.frac (26508763645) (523247050243) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-26508763645) (523247050243))
  have hInt18 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-26508763645 : Int) * (152431616511637208734877954138923184930085584120157508615149470263379039630323662671382947636306942618582073564004785476 : Int) * (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) = (-4040773694132270158340409154189864204122264599063020676051048573558870860607338148606399864174272162548569573142205637832212820020 : Int) * 523247050243 * 152301114647614030255333810746447494558488280715547110524499155431097234811153600336181838228392582417204431409406754651 := rfl
  have hBridge22 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0) = N3.frac (-4040773694132270158340409154189864204122264599063020676051048573558870860607338148606399864174272162548569573142205637832212820020) (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4040773694132270158340409154189864204122264599063020676051048573558870860607338148606399864174272162548569573142205637832212820020 : Int) * (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) = (-8081547388264540316680818308379728408244529198126041352102097147117741721214676297212799728348544325097139146284411275664425640040 : Int) * 1 * 79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) = N3.frac (-8081547388264540316680818308379728408244529198126041352102097147117741721214676297212799728348544325097139146284411275664425640040) (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (220388157137939544722740663609653639615500769351861734602223037009662008882741121209750143532701884339707058675176249605381650485847348446003027538917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26508763645 : Int) * (120413082784186417169893911318246586582400389192540934011193620612332637465537762262954414974704858927606411555778476806640625 : Int) * (220388157137939544722740663609653639615500769351861734602223037009662008882741121209750143532701884339707058675176249605381650485847348446003027538917843 : Int) = (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 523247050243 * 421193310187968704930231844234205049921617221197728204776644384806254375203493852541167957593259380333907337373496451864605854314416346633201 := rfl
  have hBridge32 : ((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) = N3.frac (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125) (220388157137939544722740663609653639615500769351861734602223037009662008882741121209750143532701884339707058675176249605381650485847348446003027538917843) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (523247050243 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-26508763645 : Int) * (-26508763645 : Int) * (273787475588000566359049 : Int) = (702714549986473686025 : Int) * 523247050243 * 523247050243 := rfl
  have hBridge37 : (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) = N3.frac (702714549986473686025) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082F01LogY ^ 2) = (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogY) := pow_two q11EdgeS003G038082F01LogY
  have hBridge39 : (q11EdgeS003G038082F01LogY ^ 2) = N3.frac (702714549986473686025) (273787475588000566359049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 273787475588000566359049 - (702714549986473686025 : Int) * 1) * (273787475588000566359049 : Int) = (273084761038014092673024 : Int) * 1 * 273787475588000566359049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2)) = N3.frac (273084761038014092673024) (273787475588000566359049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (220388157137939544722740663609653639615500769351861734602223037009662008882741121209750143532701884339707058675176249605381650485847348446003027538917843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (273787475588000566359049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (219822499544096260072330421543699019846804951523298041867735068701681953199824818683353001357674606860463981805185225880151008031657868749569248532103168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (273084761038014092673024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 273787475588000566359049 * (219822499544096260072330421543699019846804951523298041867735068701681953199824818683353001357674606860463981805185225880151008031657868749569248532103168 : Int) = (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 220388157137939544722740663609653639615500769351861734602223037009662008882741121209750143532701884339707058675176249605381650485847348446003027538917843 * (273084761038014092673024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))) = N3.frac (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125) (219822499544096260072330421543699019846804951523298041867735068701681953199824818683353001357674606860463981805185225880151008031657868749569248532103168) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (219822499544096260072330421543699019846804951523298041867735068701681953199824818683353001357674606860463981805185225880151008031657868749569248532103168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * (109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 : Int) = (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 1 * 219822499544096260072330421543699019846804951523298041867735068701681953199824818683353001357674606860463981805185225880151008031657868749569248532103168 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2)))) = N3.frac (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125) (109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G038082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G038082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((993476573197 : Int) * 274877906944 - (248369143299 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (993476573196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (248369143299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (993476573196 : Int) = (1 : Int) * 1099511627776 * (248369143299 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) / q11EdgeS003G038082F01LogDown) = N3.frac (1) (993476573196) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8081547388264540316680818308379728408244529198126041352102097147117741721214676297212799728348544325097139146284411275664425640040 : Int) * 109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 - (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193) * (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) = (-367824572890268253421825873697215482663252679288433450545636655684578001795403231302991010323971658215581630791957669107615280334779710003308562082958285 : Int) * 79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 * 109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) = N3.frac (-367824572890268253421825873697215482663252679288433450545636655684578001795403231302991010323971658215581630791957669107615280334779710003308562082958285) (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-367824572890268253421825873697215482663252679288433450545636655684578001795403231302991010323971658215581630791957669107615280334779710003308562082958285 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) * (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Int) = (4619861721402799612108076855423321819194330523102778343713179287159964507931378644767176924926764986737959764193954501363054263420737813361488601974815879402557762428623 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogK : Rat) * L2.lo)) = N3.frac (4619861721402799612108076855423321819194330523102778343713179287159964507931378644767176924926764986737959764193954501363054263420737813361488601974815879402557762428623) (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8081547388264540316680818308379728408244529198126041352102097147117741721214676297212799728348544325097139146284411275664425640040 : Int) * 109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 + (3192001951291816276376087504859989139540880233861080016690273473144126058693412372650858925973699758944986529518728375645350694580078125 : Int) * 79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193) * (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) = (-367824572890268042749697088437341241841477358529150240847541220853296900237354003790671136558755063258892516527773578738504332098706917410162719797802035 : Int) * 79691108988085001729084372590383065519006786521694566931846083664266401147850056531896479998275831681183485509280103453695370930193 * 109911249772048130036165210771849509923402475761649020933867534350840976599912409341676500678837303430231990902592612940075504015828934374784624266051584 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) = N3.frac (-367824572890268042749697088437341241841477358529150240847541220853296900237354003790671136558755063258892516527773578738504332098706917410162719797802035) (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (993476573196 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-367824572890268042749697088437341241841477358529150240847541220853296900237354003790671136558755063258892516527773578738504332098706917410162719797802035 : Int) * 993476573196 + (1 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) * (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) = (-367824572886617155209581923252333019630273368443642407092738748752249839008087827398547052787915099926091312970889485204236087311110989212917194102142003 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 * 993476573196 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) / q11EdgeS003G038082F01LogDown)) = N3.frac (-367824572886617155209581923252333019630273368443642407092738748752249839008087827398547052787915099926091312970889485204236087311110989212917194102142003) (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-367824572886617155209581923252333019630273368443642407092738748752249839008087827398547052787915099926091312970889485204236087311110989212917194102142003 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272) * (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Int) = (4619861721404540591410841860255967624647513276983601087492737008170585499423929455790295404868726750273741441397454632949210067016667410118653239784047495106842225549617 : Int) * 3627071242477588291193451955471033827472281700134417690817628633577752227797109508275324522401631013197655699785556227022491632522354834367892600779702272 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) / q11EdgeS003G038082F01LogDown)) + ((q11EdgeS003G038082F01LogK : Rat) * L2.hi)) = N3.frac (4619861721404540591410841860255967624647513276983601087492737008170585499423929455790295404868726750273741441397454632949210067016667410118653239784047495106842225549617) (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2936991071218 : Int) * 1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 ≤ (4619861721402799612108076855423321819194330523102778343713179287159964507931378644767176924926764986737959764193954501363054263420737813361488601974815879402557762428623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112655562390054760896620742712065679015497903145086335877963184848575865880197378278031895044540644481907545526398525018993654396025333744952997751195745759569744232448 rfl
  have hInt115 : (4619861721402799612108076855423321819194330523102778343713179287159964507931378644767176924926764986737959764193954501363054263420737813361488601974815879402557762428623 : Int) * 1099511627776 < ((2936991071218 : Int)+1) * 1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616866781473236164698401437592954571053300972727724834136241142533393694646225841534039200613585716028754390177621129742555166348658329798696962184804254240430255767551 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogK : Rat) * L2.lo))) = N3.frac (2936991071218) 1099511627776 := root129_rdn_cert (2936991071218 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2936991071220 : Int)-1) * 1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 < (4619861721404540591410841860255967624647513276983601087492737008170585499423929455790295404868726750273741441397454632949210067016667410118653239784047495106842225549617 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297360205634239836452494581094632508460495150456363507600520998036196311771738007159145431365327406547066894746739268367349932016723578255031380635490449269923923361791 rfl
  have hInt119 : (4619861721404540591410841860255967624647513276983601087492737008170585499423929455790295404868726750273741441397454632949210067016667410118653239784047495106842225549617 : Int) * 1099511627776 ≤ (2936991071220 : Int) * 1729522343863290925595022180305020250068798875872811170014204327381969560526423219812071095658126360510661935704019654761548820744683663543649959936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 432162138229051089142527599210387741608303725416447662413683329345773248754685212652925664292798953963595040957280386394198888727960085288618579300509550730076076638208 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) / q11EdgeS003G038082F01LogDown)) + ((q11EdgeS003G038082F01LogK : Rat) * L2.hi))) = N3.frac (2936991071220) 1099511627776 := root129_rup_cert (2936991071220 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082F01LogPositive.lo = N3.frac (1468495535609) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G038082F01LogPositive.hi = N3.frac (734247767805) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2936991071218 : Int) * 549755813888 = (1468495535609 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogK : Rat) * L2.lo))) = q11EdgeS003G038082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2936991071220 : Int) * 274877906944 = (734247767805 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082F01LogY * q11EdgeS003G038082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F01LogY) * q11EdgeS003G038082F01LogP6) / ((1 : Rat) - (q11EdgeS003G038082F01LogY ^ 2))))) + ((q11EdgeS003G038082F01LogUp - q11EdgeS003G038082F01LogDown) / q11EdgeS003G038082F01LogDown)) + ((q11EdgeS003G038082F01LogK : Rat) * L2.hi))) = q11EdgeS003G038082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082F01LogValue : QI := ⟨((1468495535609 : Rat) / 549755813888), ((734247767805 : Rat) / 274877906944)⟩
theorem q11EdgeS003G038082F01LogValue_exact : logI q11EdgeS003G038082F01LogArgument = q11EdgeS003G038082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082F01LogArgument q11EdgeS003G038082F01LogK q11EdgeS003G038082F01LogPositive q11EdgeS003G038082F01LogValue q11EdgeS003G038082F01LogK_exact q11EdgeS003G038082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01LogArgument = N3.frac (404527436762987535671955151512387196938283961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (404527436762987535671955151512387196938283961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 404527436762987535671955151512387196938283960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F01LogPositive.lo = N3.frac (1468495535609) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G038082F01LogPositive.hi = N3.frac (734247767805) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G038082F01LogValue.lo = N3.frac (1468495535609) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G038082F01LogValue.hi = N3.frac (734247767805) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1468495535609 : Int) * 549755813888 = (1468495535609 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G038082F01LogPositive.lo = q11EdgeS003G038082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (734247767805 : Int) * 274877906944 = (734247767805 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G038082F01LogPositive.hi = q11EdgeS003G038082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082F01AtanMagnitude : Rat := ((19923103739794448277781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082F01AtanReduced : Rat := ((2756333458850000000000 : Rat) / 19923103739794448277781)
def q11EdgeS003G038082F01AtanRatio : Rat := ((-8897769904394448277781 : Rat) / 82448748418027793111124)
def q11EdgeS003G038082F01AtanDown : Rat := ((-3708061697 : Rat) / 34359738368)
def q11EdgeS003G038082F01AtanUp : Rat := ((-118657974303 : Rat) / 1099511627776)
def q11EdgeS003G038082F01AtanIndex : Nat := 1
theorem q11EdgeS003G038082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082F01AtanArgument = q11EdgeS003G038082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082F01AtanArgument = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (19923103739794448277781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19923103739794448277781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082F01AtanMagnitude = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19923103739794448277781 : Int) * 2756333458850000000000 = (19923103739794448277781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082F01AtanArgument = q11EdgeS003G038082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082F01AtanMagnitude = q11EdgeS003G038082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G038082F01AtanMagnitude = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (19923103739794448277781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17166770280944448277780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (19923103739794448277781 : Int) = (2756333458850000000000 : Int) * 1 * (19923103739794448277781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082F01AtanMagnitude) = N3.frac (2756333458850000000000) (19923103739794448277781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082F01AtanReduced = N3.frac (2756333458850000000000) (19923103739794448277781) := rfl
  have hInt14 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 19923103739794448277781 = (2756333458850000000000 : Int) * 19923103739794448277781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082F01AtanMagnitude) = q11EdgeS003G038082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082F01AtanIndex_exact : atIdx q11EdgeS003G038082F01AtanReduced = q11EdgeS003G038082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G038082F01AtanReduced = N3.frac (2756333458850000000000) (19923103739794448277781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (19923103739794448277781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19923103739794448277780 rfl
  have hInt12 : (1 : Int) * 19923103739794448277781 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2127563931005551722219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (19923103739794448277781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19923103739794448277780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 19923103739794448277781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37718643548583344833342 rfl
  have hBridge25 : q11EdgeS003G038082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082F01AtanIndex]
theorem q11EdgeS003G038082F01AtanRatio_exact : (q11EdgeS003G038082F01AtanReduced - (q11EdgeS003G038082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082F01AtanReduced * ((q11EdgeS003G038082F01AtanIndex : Rat) / 4)) = q11EdgeS003G038082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G038082F01AtanReduced = N3.frac (2756333458850000000000) (19923103739794448277781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79692414959177793111124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 19923103739794448277781) * (79692414959177793111124 : Int) = (-8897769904394448277781 : Int) * 19923103739794448277781 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082F01AtanReduced - ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-8897769904394448277781) (79692414959177793111124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (19923103739794448277781 : Int) = (689083364712500000000 : Int) * 19923103739794448277781 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082F01AtanReduced * ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (19923103739794448277781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 19923103739794448277781 + (689083364712500000000 : Int) * 1) * (19923103739794448277781 : Int) = (20612187104506948277781 : Int) * 1 * 19923103739794448277781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082F01AtanReduced * ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (20612187104506948277781) (19923103739794448277781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79692414959177793111124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (19923103739794448277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (82448748418027793111124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20612187104506948277781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-8897769904394448277781 : Int) * 19923103739794448277781 * (82448748418027793111124 : Int) = (-8897769904394448277781 : Int) * 79692414959177793111124 * (20612187104506948277781 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F01AtanReduced - ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F01AtanReduced * ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-8897769904394448277781) (82448748418027793111124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082F01AtanRatio = N3.frac (-8897769904394448277781) (82448748418027793111124) := rfl
  have hInt35 : (82448748418027793111124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (82448748418027793111124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-8897769904394448277781 : Int) * 82448748418027793111124 = (-8897769904394448277781 : Int) * 82448748418027793111124 := rfl
  have hBridge38 : ((q11EdgeS003G038082F01AtanReduced - ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F01AtanReduced * ((q11EdgeS003G038082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082F01AtanDown_exact : rdn q11EdgeS003G038082F01AtanRatio = q11EdgeS003G038082F01AtanDown := by
  have hBridge1 : q11EdgeS003G038082F01AtanRatio = N3.frac (-8897769904394448277781) (82448748418027793111124) := rfl
  have hInt2 : 0 < (82448748418027793111124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-118657974304 : Int) * 82448748418027793111124 ≤ (-8897769904394448277781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26258803857152685312640 rfl
  have hInt4 : (-8897769904394448277781 : Int) * 1099511627776 < ((-118657974304 : Int)+1) * 82448748418027793111124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56189944560875107798483 rfl
  have hBridge5 : (rdn q11EdgeS003G038082F01AtanRatio) = N3.frac (-118657974304) 1099511627776 := root129_rdn_cert (-118657974304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118657974304 : Int) * 34359738368 = (-3708061697 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082F01AtanRatio) = q11EdgeS003G038082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082F01AtanUp_exact : rup q11EdgeS003G038082F01AtanRatio = q11EdgeS003G038082F01AtanUp := by
  have hBridge1 : q11EdgeS003G038082F01AtanRatio = N3.frac (-8897769904394448277781) (82448748418027793111124) := rfl
  have hInt2 : 0 < (82448748418027793111124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-118657974303 : Int)-1) * 82448748418027793111124 < (-8897769904394448277781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26258803857152685312639 rfl
  have hInt4 : (-8897769904394448277781 : Int) * 1099511627776 ≤ (-118657974303 : Int) * 82448748418027793111124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56189944560875107798484 rfl
  have hBridge5 : (rup q11EdgeS003G038082F01AtanRatio) = N3.frac (-118657974303) 1099511627776 := root129_rup_cert (-118657974303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F01AtanUp = N3.frac (-118657974303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-118657974303 : Int) * 1099511627776 = (-118657974303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082F01AtanRatio) = q11EdgeS003G038082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082F01AtanH0 : Rat := ((7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357 : Rat) / (3465 * 2 ^ 350))
def q11EdgeS003G038082F01AtanH1 : Rat := ((2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467 : Rat) / (3465 * 2 ^ 280))
def q11EdgeS003G038082F01AtanH2 : Rat := ((1130933434246891074287870217494326674906462856871112072964485148357 : Rat) / (3465 * 2 ^ 210))
def q11EdgeS003G038082F01AtanH3 : Rat := ((136747845305326370497530565580512139236728895 : Rat) / (693 * 2 ^ 140))
def q11EdgeS003G038082F01AtanH4 : Rat := ((12862760333952697659383 : Rat) / (99 * 2 ^ 70))
def q11EdgeS003G038082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F01AtanP1 : Rat := ((13749721548758519809 : Rat) / (1 * 2 ^ 70))
def q11EdgeS003G038082F01AtanP2 : Rat := ((189054842668394388629359640964645396481 : Rat) / (1 * 2 ^ 140))
def q11EdgeS003G038082F01AtanP3 : Rat := ((2599451444134773987050748002812941960830620474479497392129 : Rat) / (1 * 2 ^ 210))
def q11EdgeS003G038082F01AtanP4 : Rat := ((35741733536371355518771425718710974540506958515018057100419594631985687183361 : Rat) / (1 * 2 ^ 280))
def q11EdgeS003G038082F01AtanP5 : Rat := ((491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049 : Rat) / (1 * 2 ^ 350))
def q11EdgeS003G038082F01AtanP6 : Rat := ((6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS003G038082F01AtanH6_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 6 0 = q11EdgeS003G038082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082F01AtanH5_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 5 1 = q11EdgeS003G038082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13749721548758519809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH6)) = q11EdgeS003G038082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 5 0 q11EdgeS003G038082F01AtanH6 q11EdgeS003G038082F01AtanH5 q11EdgeS003G038082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0d257613c8ebdb0b : q11EdgeS003G038082F01AtanH4 = N3.frac (12862760333952697659383) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanH4_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 4 2 = q11EdgeS003G038082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH4 = N3.frac (12862760333952697659383) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_0d257613c8ebdb0b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13749721548758519809 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-13749721548758519809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH5) = N3.frac (-13749721548758519809) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-13749721548758519809 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12862760333952697659383 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH5)) = N3.frac (12862760333952697659383) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12862760333952697659383 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12862760333952697659383 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH5)) = q11EdgeS003G038082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 4 1 q11EdgeS003G038082F01AtanH5 q11EdgeS003G038082F01AtanH4 q11EdgeS003G038082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a622edc0bc5f1c0a : q11EdgeS003G038082F01AtanH3 = N3.frac (136747845305326370497530565580512139236728895) (((693 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanH3_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 3 3 = q11EdgeS003G038082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH3 = N3.frac (136747845305326370497530565580512139236728895) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a622edc0bc5f1c0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH4 = N3.frac (12862760333952697659383) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_0d257613c8ebdb0b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-13749721548758519809 : Int) * (12862760333952697659383 : Int) * (((99 * 2 ^ 140 : Nat) : Int) : Int) = (-176859372940265741531670175928513940217847 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH4) = N3.frac (-176859372940265741531670175928513940217847) (((99 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 140 : Nat) : Int) + (-176859372940265741531670175928513940217847 : Int) * 7) * (((693 * 2 ^ 140 : Nat) : Int) : Int) = (136747845305326370497530565580512139236728895 : Int) * 7 * ((99 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH4)) = N3.frac (136747845305326370497530565580512139236728895) (((693 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (136747845305326370497530565580512139236728895 : Int) * ((693 * 2 ^ 140 : Nat) : Int) = (136747845305326370497530565580512139236728895 : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH4)) = q11EdgeS003G038082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 3 2 q11EdgeS003G038082F01AtanH4 q11EdgeS003G038082F01AtanH3 q11EdgeS003G038082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3bf01dc69c44f930 : q11EdgeS003G038082F01AtanH2 = N3.frac (1130933434246891074287870217494326674906462856871112072964485148357) (((3465 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanH2_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 2 4 = q11EdgeS003G038082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH2 = N3.frac (1130933434246891074287870217494326674906462856871112072964485148357) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3bf01dc69c44f930
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH3 = N3.frac (136747845305326370497530565580512139236728895) (((693 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_a622edc0bc5f1c0a
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-13749721548758519809 : Int) * (136747845305326370497530565580512139236728895 : Int) * (((693 * 2 ^ 210 : Nat) : Int) : Int) = (-1880244795340942585104685203583445009314619602591754467220181055 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((693 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH3) = N3.frac (-1880244795340942585104685203583445009314619602591754467220181055) (((693 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 210 : Nat) : Int) + (-1880244795340942585104685203583445009314619602591754467220181055 : Int) * 5) * (((3465 * 2 ^ 210 : Nat) : Int) : Int) = (1130933434246891074287870217494326674906462856871112072964485148357 : Int) * 5 * ((693 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH3)) = N3.frac (1130933434246891074287870217494326674906462856871112072964485148357) (((3465 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1130933434246891074287870217494326674906462856871112072964485148357 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) = (1130933434246891074287870217494326674906462856871112072964485148357 : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH3)) = q11EdgeS003G038082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 2 3 q11EdgeS003G038082F01AtanH3 q11EdgeS003G038082F01AtanH2 q11EdgeS003G038082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b8663e9eafd952e7 : q11EdgeS003G038082F01AtanH1 = N3.frac (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467) (((3465 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanH1_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 1 5 = q11EdgeS003G038082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH1 = N3.frac (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b8663e9eafd952e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH2 = N3.frac (1130933434246891074287870217494326674906462856871112072964485148357) (((3465 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_3bf01dc69c44f930
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13749721548758519809 : Int) * (1130933434246891074287870217494326674906462856871112072964485148357 : Int) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (-15550019811075954768681463761021830178103168355616024827422199950292835035151088303813 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH2) = N3.frac (-15550019811075954768681463761021830178103168355616024827422199950292835035151088303813) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) + (-15550019811075954768681463761021830178103168355616024827422199950292835035151088303813 : Int) * 3) * (((3465 * 2 ^ 280 : Nat) : Int) : Int) = (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467 : Int) * 3 * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH2)) = N3.frac (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467) (((3465 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) = (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467 : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH2)) = q11EdgeS003G038082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 1 4 q11EdgeS003G038082F01AtanH2 q11EdgeS003G038082F01AtanH1 q11EdgeS003G038082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21c1a5eede4256e5 : q11EdgeS003G038082F01AtanH0 = N3.frac (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357) (((3465 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanH0_exact : hsum (-q11EdgeS003G038082F01AtanDown ^ 2) 0 6 = q11EdgeS003G038082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge8 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (-13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F01AtanH0 = N3.frac (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_21c1a5eede4256e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F01AtanH1 = N3.frac (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467) (((3465 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b8663e9eafd952e7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-13749721548758519809 : Int) * (2228232550709641122143297038620142506993876730749605122218421133298141614376864727089467 : Int) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (-30637577118137513757252451034106640955608863706801416283435533523178576517863953448135274820545655634751803 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((3465 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH1) = N3.frac (-30637577118137513757252451034106640955608863706801416283435533523178576517863953448135274820545655634751803) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) + (-30637577118137513757252451034106640955608863706801416283435533523178576517863953448135274820545655634751803 : Int) * 1) * (((3465 * 2 ^ 350 : Nat) : Int) : Int) = (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357 : Int) * 1 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH1)) = N3.frac (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357) (((3465 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) = (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357 : Int) * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F01AtanDown ^ 2)) * q11EdgeS003G038082F01AtanH1)) = q11EdgeS003G038082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F01AtanDown ^ 2) 0 5 q11EdgeS003G038082F01AtanH1 q11EdgeS003G038082F01AtanH0 q11EdgeS003G038082F01AtanH1_exact hBridge33
theorem q11EdgeS003G038082F01AtanP0_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3a29c85930f9eaf9 : q11EdgeS003G038082F01AtanP1 = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP1_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP1 = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3a29c85930f9eaf9
  have hBridge2 : q11EdgeS003G038082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP0 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13749721548758519809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (13749721548758519809 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP0 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 0 q11EdgeS003G038082F01AtanP0 q11EdgeS003G038082F01AtanP1 q11EdgeS003G038082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3b992474a8b2a9c0 : q11EdgeS003G038082F01AtanP2 = N3.frac (189054842668394388629359640964645396481) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP2_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP2 = N3.frac (189054842668394388629359640964645396481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3b992474a8b2a9c0
  have hBridge2 : q11EdgeS003G038082F01AtanP1 = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3a29c85930f9eaf9
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13749721548758519809 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (189054842668394388629359640964645396481 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP1 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (189054842668394388629359640964645396481) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189054842668394388629359640964645396481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (189054842668394388629359640964645396481 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP1 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 1 q11EdgeS003G038082F01AtanP1 q11EdgeS003G038082F01AtanP2 q11EdgeS003G038082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_92dc8c6d7ebf3e95 : q11EdgeS003G038082F01AtanP3 = N3.frac (2599451444134773987050748002812941960830620474479497392129) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP3_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP3 = N3.frac (2599451444134773987050748002812941960830620474479497392129) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_92dc8c6d7ebf3e95
  have hBridge2 : q11EdgeS003G038082F01AtanP2 = N3.frac (189054842668394388629359640964645396481) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_3b992474a8b2a9c0
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189054842668394388629359640964645396481 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (2599451444134773987050748002812941960830620474479497392129 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP2 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (2599451444134773987050748002812941960830620474479497392129) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2599451444134773987050748002812941960830620474479497392129 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (2599451444134773987050748002812941960830620474479497392129 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP2 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 2 q11EdgeS003G038082F01AtanP2 q11EdgeS003G038082F01AtanP3 q11EdgeS003G038082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9635f6cd623abe3e : q11EdgeS003G038082F01AtanP4 = N3.frac (35741733536371355518771425718710974540506958515018057100419594631985687183361) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP4_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP4 = N3.frac (35741733536371355518771425718710974540506958515018057100419594631985687183361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9635f6cd623abe3e
  have hBridge2 : q11EdgeS003G038082F01AtanP3 = N3.frac (2599451444134773987050748002812941960830620474479497392129) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_92dc8c6d7ebf3e95
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2599451444134773987050748002812941960830620474479497392129 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (35741733536371355518771425718710974540506958515018057100419594631985687183361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP3 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (35741733536371355518771425718710974540506958515018057100419594631985687183361) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35741733536371355518771425718710974540506958515018057100419594631985687183361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (35741733536371355518771425718710974540506958515018057100419594631985687183361 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP3 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 3 q11EdgeS003G038082F01AtanP3 q11EdgeS003G038082F01AtanP4 q11EdgeS003G038082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3fe0de18deaf2701 : q11EdgeS003G038082F01AtanP5 = N3.frac (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP5_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP5 = N3.frac (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3fe0de18deaf2701
  have hBridge2 : q11EdgeS003G038082F01AtanP4 = N3.frac (35741733536371355518771425718710974540506958515018057100419594631985687183361) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_9635f6cd623abe3e
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35741733536371355518771425718710974540506958515018057100419594631985687183361 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP4 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP4 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 4 q11EdgeS003G038082F01AtanP4 q11EdgeS003G038082F01AtanP5 q11EdgeS003G038082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d838865dd3616c45 : q11EdgeS003G038082F01AtanP6 = N3.frac (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanP6_exact : (q11EdgeS003G038082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G038082F01AtanP6 = N3.frac (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d838865dd3616c45
  have hBridge2 : q11EdgeS003G038082F01AtanP5 = N3.frac (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_3fe0de18deaf2701
  have hBridge3 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3708061697 : Int) * (-3708061697 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (13749721548758519809 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F01AtanDown ^ 2) = (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanDown) := pow_two q11EdgeS003G038082F01AtanDown
  have hBridge10 : (q11EdgeS003G038082F01AtanDown ^ 2) = N3.frac (13749721548758519809) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (491438883795030281601757485832411271174502262472555062258716120456200097832757377495884733698049 : Int) * (13749721548758519809 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F01AtanP5 * (q11EdgeS003G038082F01AtanDown ^ 2)) = N3.frac (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F01AtanP5 * (q11EdgeS003G038082F01AtanDown ^ 2)) = q11EdgeS003G038082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F01AtanDown ^ 2) 5 q11EdgeS003G038082F01AtanP5 q11EdgeS003G038082F01AtanP6 q11EdgeS003G038082F01AtanP5_exact hBridge19
def q11EdgeS003G038082F01AtanSeries : QI := ⟨((-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753 : Rat) / (45045 * 2 ^ 455)), ((-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583 : Rat) / (45045 * 2 ^ 455))⟩
def q11EdgeS003G038082F01AtanShifted : QI := ⟨((54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207 : Rat) / (4295825958251953125 * 2 ^ 455)), ((54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G038082F01AtanPositive : QI := ⟨((572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Rat) / (4295825958251953125 * 2 ^ 455)), ((572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Rat) / (4295825958251953125 * 2 ^ 455))⟩
def q11EdgeS003G038082F01AtanValue : QI := ⟨((1575952455503 : Rat) / 1099511627776), ((1575952455505 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e79137b53f4fa1b : q11EdgeS003G038082F01AtanSeries.lo = N3.frac (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e0cdbe5456645fe : q11EdgeS003G038082F01AtanSeries.hi = N3.frac (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583) (((45045 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanSeries_exact : atser q11EdgeS003G038082F01AtanRatio = q11EdgeS003G038082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082F01AtanRatio q11EdgeS003G038082F01AtanDown q11EdgeS003G038082F01AtanUp q11EdgeS003G038082F01AtanH0 q11EdgeS003G038082F01AtanP6 q11EdgeS003G038082F01AtanSeries
    q11EdgeS003G038082F01AtanDown_exact q11EdgeS003G038082F01AtanUp_exact q11EdgeS003G038082F01AtanH0_exact q11EdgeS003G038082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01AtanDown = N3.frac (-3708061697) (34359738368) := rfl
  have hBridge5 : q11EdgeS003G038082F01AtanUp = N3.frac (-118657974303) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082F01AtanH0 = N3.frac (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357) (((3465 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_21c1a5eede4256e5
  have hBridge7 : q11EdgeS003G038082F01AtanP6 = N3.frac (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_d838865dd3616c45
  have hInt8 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3708061697 : Int) * 1 < (0 : Int) * 34359738368 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3708061696 rfl
  have hBridge11 : q11EdgeS003G038082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3708061697 : Int) * (7916335127287460273974241951187624608904488823761292677467309794952509189128735906514479011706039848277020357 : Int) * (((3465 * 2 ^ 385 : Nat) : Int) : Int) = (-29354259066110250950333012543809374472693340138753832848523106420296323258248794416974912399217580984951710631080965829 : Int) * 34359738368 * ((3465 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) = N3.frac (-29354259066110250950333012543809374472693340138753832848523106420296323258248794416974912399217580984951710631080965829) (((3465 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G038082F01AtanDown) = N3.frac (3708061697) (34359738368) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3708061697) (34359738368))
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3708061697 : Int) * (6757147810414362006523572421969991274284045829914372759955900925818042535644430104685021044173825447350511991152641 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) = N3.frac (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat)) = N3.frac (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-29354259066110250950333012543809374472693340138753832848523106420296323258248794416974912399217580984951710631080965829 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) - (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat))) = N3.frac (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-29354259066110250950333012543809374472693340138753832848523106420296323258248794416974912399217580984951710631080965829 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (25055920976764913455082123025512445927596891440098062420972651632152721917939868482576226783539907151284323647732310972491777 : Int) * ((3465 * 2 ^ 385 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-450520099715545433068229003775928971189305118098337780703410809930074063678350908628934597740124310772366147564545395104518949201456347073143 : Int) * ((3465 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) + (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat))) = N3.frac (-450520099715545433068229003775928971189305118098337780703410809930074063678350908628934597740124310772366147564545395104518949201456347073143) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-118657974303 : Int) * 34359738368 - (-3708061697 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge44 : (q11EdgeS003G038082F01AtanUp - q11EdgeS003G038082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-450520099715545433068229003775928971189305118098337780703410809930074063678350908628934597740124310772366147564545395104518949201456347073143 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 455 : Nat) : Int)) * (((45045 * 2 ^ 455 : Nat) : Int) : Int) = (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) + (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F01AtanUp - q11EdgeS003G038082F01AtanDown)) = N3.frac (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583) (((45045 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G038082F01AtanSeries.lo = N3.frac (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0e79137b53f4fa1b
  have hBridge53 : q11EdgeS003G038082F01AtanSeries.hi = N3.frac (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3e0cdbe5456645fe
  have hInt54 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) - (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat))) = q11EdgeS003G038082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) = (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G038082F01AtanDown * q11EdgeS003G038082F01AtanH0) + (((-q11EdgeS003G038082F01AtanDown) * q11EdgeS003G038082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F01AtanUp - q11EdgeS003G038082F01AtanDown)) = q11EdgeS003G038082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_41ec63269c1b74d0 : q11EdgeS003G038082F01AtanShifted.lo = N3.frac (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af196f248077b146 : q11EdgeS003G038082F01AtanShifted.hi = N3.frac (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanShifted_exact : atanS q11EdgeS003G038082F01AtanReduced = q11EdgeS003G038082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082F01AtanReduced q11EdgeS003G038082F01AtanRatio q11EdgeS003G038082F01AtanIndex q11EdgeS003G038082F01AtanSeries q11EdgeS003G038082F01AtanShifted
    q11EdgeS003G038082F01AtanIndex_exact q11EdgeS003G038082F01AtanRatio_exact q11EdgeS003G038082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082F01AtanSeries.lo = N3.frac (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_0e79137b53f4fa1b
  have hBridge9 : q11EdgeS003G038082F01AtanSeries.hi = N3.frac (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583) (((45045 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3e0cdbe5456645fe
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-450520099715719070600597984626172690301871919348616027161090689502651404154161726991825921028708564023976079121103795467397734116495715087753 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082F01AtanSeries.lo) = N3.frac (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 455 : Nat) : Int) + (-450520099711733943005616940014035975982862088147736758118562675847171407040509550694055923234819267830381254763782547597873550523079999998583 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082F01AtanSeries.hi) = N3.frac (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082F01AtanShifted.lo = N3.frac (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_41ec63269c1b74d0
  have hBridge21 : q11EdgeS003G038082F01AtanShifted.hi = N3.frac (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af196f248077b146
  have hInt22 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082F01AtanSeries.lo) = q11EdgeS003G038082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082F01AtanSeries.hi) = q11EdgeS003G038082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49138021604317bf : q11EdgeS003G038082F01AtanPositive.lo = N3.frac (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bfa7e71bbc7814b0 : q11EdgeS003G038082F01AtanPositive.hi = N3.frac (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS003G038082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F01AtanPositive_exact : atanP q11EdgeS003G038082F01AtanMagnitude = q11EdgeS003G038082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082F01AtanMagnitude q11EdgeS003G038082F01AtanReduced q11EdgeS003G038082F01AtanShifted q11EdgeS003G038082F01AtanPositive
    q11EdgeS003G038082F01AtanReduced_exact q11EdgeS003G038082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01AtanMagnitude = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (19923103739794448277781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17166770280944448277780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082F01AtanShifted.lo = N3.frac (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_41ec63269c1b74d0
  have hBridge24 : q11EdgeS003G038082F01AtanShifted.hi = N3.frac (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_af196f248077b146
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (54944134209732374743664741616903700312078731852111260143101177321329129519746509973155212684828273071542173388892464689290131351198769420075582025284371769 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F01AtanShifted.hi) = N3.frac (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) - (54944134209352323359371891132234397267805625307805844885597885611517630966265466523808143578005810358835677819429876693659921635682792929546129422004075207 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) = (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F01AtanShifted.lo) = N3.frac (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082F01AtanPositive.lo = N3.frac (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_49138021604317bf
  have hBridge46 : q11EdgeS003G038082F01AtanPositive.hi = N3.frac (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bfa7e71bbc7814b0
  have hInt47 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F01AtanShifted.hi) = q11EdgeS003G038082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) = (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F01AtanShifted.lo) = q11EdgeS003G038082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082F01AtanValue_exact : atanI q11EdgeS003G038082F01AtanArgument = q11EdgeS003G038082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082F01AtanArgument q11EdgeS003G038082F01AtanMagnitude q11EdgeS003G038082F01AtanPositive q11EdgeS003G038082F01AtanValue
    q11EdgeS003G038082F01AtanMagnitude_exact q11EdgeS003G038082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01AtanArgument = N3.frac (19923103739794448277781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (19923103739794448277781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19923103739794448277781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F01AtanPositive.lo = N3.frac (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_49138021604317bf
  have hBridge10 : q11EdgeS003G038082F01AtanPositive.hi = N3.frac (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953) (((4295825958251953125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bfa7e71bbc7814b0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1575952455503 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) ≤ (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 36086549928250937780988006459057386821738094912847357878605103055987004645656971051775411825374651425330385162012751427736138024542901487144883527285211136 rfl
  have hInt13 : (572846138315115856916810241924288883162730221594260852417770532319557812553241001836789563085432844228927244387065472202915622386640028281683497761593703111 : Int) * 1099511627776 < ((1575952455503 : Int)+1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 363577150461099799338082927700063270526403690880124346532768505612126969146677128755698658968100443919939973550807805029979512980839754512855116472714788863 rfl
  have hBridge14 : (rdn q11EdgeS003G038082F01AtanPositive.lo) = N3.frac (1575952455503) 1099511627776 := root129_rdn_cert (1575952455503 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1575952455505 : Int)-1) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) < (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 54293767918428784630025965295968038453640080977158671130607647335977086977726722622935094669620457133636541072176318492925452610431745147503588781512982527 rfl
  have hInt17 : (572846138315495908303101410910904939892598682809361870962014532958334169628778913329477202061216977440671110310495435675272183895720107554501528619900912953 : Int) * 1099511627776 ≤ (1575952455505 : Int) * ((4295825958251953125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 345369932470921952489044968863152618894501704815813033280765961332136886814607377184538976123854638211633817640644237964790198394950910852496411218487017472 rfl
  have hBridge18 : (rup q11EdgeS003G038082F01AtanPositive.hi) = N3.frac (1575952455505) 1099511627776 := root129_rup_cert (1575952455505 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082F01AtanValue.lo = N3.frac (1575952455503) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082F01AtanValue.hi = N3.frac (1575952455505) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1575952455503 : Int) * 1099511627776 = (1575952455503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082F01AtanPositive.lo) = q11EdgeS003G038082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1575952455505 : Int) * 1099511627776 = (1575952455505 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082F01AtanPositive.hi) = q11EdgeS003G038082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082F01 : EV := ⟨⟨((2210909113627 : Rat) / 1099511627776), ((2210909113633 : Rat) / 1099511627776)⟩, ⟨((1468495535609 : Rat) / 1099511627776), ((734247767805 : Rat) / 549755813888)⟩, ⟨((1575952455503 : Rat) / 1099511627776), ((1575952455505 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082F01AtU_exact : edge q11EdgeS003G038082F01U q11EdgeS003G038082Y = q11EdgeS003G038082F01 := by
  refine q11Edge082_exact q11EdgeS003G038082F01U q11EdgeS003G038082Y q11EdgeS003G038082F01LogArgument q11EdgeS003G038082F01AtanArgument q11EdgeS003G038082F01LogValue q11EdgeS003G038082F01AtanValue q11EdgeS003G038082F01
    q11EdgeS003G038082F01LogArgument_exact q11EdgeS003G038082F01AtanArgument_exact q11EdgeS003G038082F01LogValue_exact q11EdgeS003G038082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F01U = N3.frac (19923103739794448277781) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (19923103739794448277781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19923103739794448277781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082F01LogValue.lo = N3.frac (1468495535609) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G038082F01LogValue.hi = N3.frac (734247767805) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1468495535609 : Int) * (1099511627776 : Int) = (1468495535609 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) = N3.frac (1468495535609) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (734247767805 : Int) * (549755813888 : Int) = (734247767805 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) = N3.frac (734247767805) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082F01AtanValue.lo = N3.frac (1575952455503) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082F01AtanValue.hi = N3.frac (1575952455505) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1468495535609 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (368983907833 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) - (1 : Rat)) = N3.frac (368983907833) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19923103739794448277781 : Int) * (368983907833 : Int) * (5816140973055933452030543134720000 : Int) = (7351304674071612317693830085758573 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) - (1 : Rat))) = N3.frac (7351304674071612317693830085758573) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1575952455503 : Int) * (9087720270399896018797723648 : Int) = (6787266379155835478986796875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.lo) = N3.frac (6787266379155835478986796875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((7351304674071612317693830085758573 : Int) * 9087720270399896018797723648 + (6787266379155835478986796875 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (11695155156731347024245380085758573 : Int) * 5816140973055933452030543134720000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.lo)) = N3.frac (11695155156731347024245380085758573) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((734247767805 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (184491953917 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) - (1 : Rat)) = N3.frac (184491953917) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19923103739794448277781 : Int) * (184491953917 : Int) * (2908070486527966726015271567360000 : Int) = (3675652337045767710716812267018177 : Int) * 5289749399758814845000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) - (1 : Rat))) = N3.frac (3675652337045767710716812267018177) (2908070486527966726015271567360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1575952455505 : Int) * (9087720270399896018797723648 : Int) = (6787266379164449021045703125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.hi) = N3.frac (6787266379164449021045703125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2908070486527966726015271567360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3675652337045767710716812267018177 : Int) * 9087720270399896018797723648 + (6787266379164449021045703125 : Int) * 2908070486527966726015271567360000) * (2908070486527966726015271567360000 : Int) = (5847577578378391397451437267018177 : Int) * 2908070486527966726015271567360000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.hi)) = N3.frac (5847577578378391397451437267018177) (2908070486527966726015271567360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2210909113627 : Int) * 5816140973055933452030543134720000 ≤ (11695155156731347024245380085758573 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1792652231225150825037826147483648 rfl
  have hInt80 : (11695155156731347024245380085758573 : Int) * 1099511627776 < ((2210909113627 : Int)+1) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4023488741830782626992716987236351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.lo))) = N3.frac (2210909113627) 1099511627776 := root129_rdn_cert (2210909113627 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2908070486527966726015271567360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2210909113633 : Int)-1) * 2908070486527966726015271567360000 < (5847577578378391397451437267018177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 339436482652111082235568798564351 rfl
  have hInt84 : (5847577578378391397451437267018177 : Int) * 1099511627776 ≤ (2210909113633 : Int) * 2908070486527966726015271567360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2568634003875855643779702768795648 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.hi))) = N3.frac (2210909113633) 1099511627776 := root129_rup_cert (2210909113633 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082F01.g.lo = N3.frac (2210909113627) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2210909113627 : Int) * 1099511627776 = (2210909113627 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.lo))) = q11EdgeS003G038082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082F01.g.hi = N3.frac (2210909113633) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2210909113633 : Int) * 1099511627776 = (2210909113633 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F01AtanValue.hi))) = q11EdgeS003G038082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082F01.l.lo = N3.frac (1468495535609) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1468495535609 : Int) * 1099511627776 = (1468495535609 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.lo) = q11EdgeS003G038082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082F01.l.hi = N3.frac (734247767805) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (734247767805 : Int) * 549755813888 = (734247767805 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F01LogValue.hi) = q11EdgeS003G038082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082F01.a.lo = N3.frac (1575952455503) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1575952455503 : Int) * 1099511627776 = (1575952455503 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082F01AtanValue.lo = q11EdgeS003G038082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082F01.a.hi = N3.frac (1575952455505) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1575952455505 : Int) * 1099511627776 = (1575952455505 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082F01AtanValue.hi = q11EdgeS003G038082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082F01_exact : edge (q11EdgeS003G038082X + frequencyEdge 1) q11EdgeS003G038082Y = q11EdgeS003G038082F01 := by
  rw [q11EdgeS003G038082F01U_exact]
  exact q11EdgeS003G038082F01AtU_exact

end Li2Lean.P0.Q11Data
end
