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
def q11EdgeS003G038082P00U : Rat := ((10666042290216522299031 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082P00LogArgument : Rat := ((121361832273063320739754725947957669783538961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082P00AtanArgument : Rat := ((10666042290216522299031 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082P00U_exact : q11EdgeS003G038082X - pinnedEdge 0 = q11EdgeS003G038082P00U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (8 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (10666042290216522299031 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 0) = N3.frac (10666042290216522299031) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P00U = N3.frac (10666042290216522299031) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10666042290216522299031 : Int) * 5289749399758814845000 = (10666042290216522299031 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 0) = q11EdgeS003G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P00LogArgument_exact : q11EdgeS003G038082P00U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P00LogArgument := by
  have hBridge1 : q11EdgeS003G038082P00U = N3.frac (10666042290216522299031) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10666042290216522299031 : Int) * (10666042290216522299031 : Int) * (27981448712248741942157856278992374025000000 : Int) = (113764458136687316096432225947957669783538961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082P00U * q11EdgeS003G038082P00U) = N3.frac (113764458136687316096432225947957669783538961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00U ^ 2) = (q11EdgeS003G038082P00U * q11EdgeS003G038082P00U) := pow_two q11EdgeS003G038082P00U
  have hBridge8 : (q11EdgeS003G038082P00U ^ 2) = N3.frac (113764458136687316096432225947957669783538961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((113764458136687316096432225947957669783538961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P00U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P00LogArgument = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 = (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P00U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P00AtanArgument_exact : q11EdgeS003G038082P00U / q11EdgeS003G038082Y = q11EdgeS003G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P00U = N3.frac (10666042290216522299031) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10666042290216522299031 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (10666042290216522299031 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P00U / q11EdgeS003G038082Y) = N3.frac (10666042290216522299031) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P00AtanArgument = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (10666042290216522299031 : Int) * 2756333458850000000000 = (10666042290216522299031 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P00U / q11EdgeS003G038082Y) = q11EdgeS003G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P00LogK : Int := 2
def q11EdgeS003G038082P00LogDown : Rat := ((1192207264933 : Rat) / 1099511627776)
def q11EdgeS003G038082P00LogUp : Rat := ((596103632467 : Rat) / 549755813888)
def q11EdgeS003G038082P00LogY : Rat := ((92695637157 : Rat) / 2291718892709)
theorem q11EdgeS003G038082P00LogK_exact : logRed q11EdgeS003G038082P00LogArgument = q11EdgeS003G038082P00LogK := by
  have hBridge1 : q11EdgeS003G038082P00LogArgument = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1789110155968789893285689969421505744166641 : Int) * 121361832273063320739754725947957669783538961 + (-7759772873077546595298705722966715358909548 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P00LogArgument.num = (121361832273063320739754725947957669783538961 : Int) ∧ q11EdgeS003G038082P00LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (1789110155968789893285689969421505744166641) (-7759772873077546595298705722966715358909548) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 121361832273063320739754725947957669783538961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (121361832273063320739754725947957669783538961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 121361832273063320739754725947957669783538961 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (121361832273063320739754725947957669783538961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P00LogArgument / pow2z (2 : Int)) = N3.frac (121361832273063320739754725947957669783538961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (111925794848994967768631425115969496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111925794848994967768631425115969496099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (121361832273063320739754725947957669783538961 : Int) * 3 ≤ (4 : Int) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83617682576789908855261522620004975049383117 rfl
  have hBridge42 : (q11EdgeS003G038082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (111925794848994967768631425115969496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111925794848994967768631425115969496099999999 rfl
  have hInt45 : (2 : Int) * 111925794848994967768631425115969496100000000 ≤ (121361832273063320739754725947957669783538961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 140233907121200026682001327611934017150616883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 121361832273063320739754725947957669783538961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G038082P00LogDown_exact : rdn (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK) = q11EdgeS003G038082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogArgument = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121361832273063320739754725947957669783538961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK) = N3.frac (121361832273063320739754725947957669783538961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111925794848994967768631425115969496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1192207264933 : Int) * 111925794848994967768631425115969496100000000 ≤ (121361832273063320739754725947957669783538961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61391637167137911963726880403602317725780736 rfl
  have hInt18 : (121361832273063320739754725947957669783538961 : Int) * 1099511627776 < ((1192207264933 : Int)+1) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50534157681857055804904544712367178374219263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK)) = N3.frac (1192207264933) 1099511627776 := root129_rdn_cert (1192207264933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P00LogDown = N3.frac (1192207264933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192207264933 : Int) * 1099511627776 = (1192207264933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK)) = q11EdgeS003G038082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P00LogUp_exact : rup (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK) = q11EdgeS003G038082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogArgument = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121361832273063320739754725947957669783538961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (121361832273063320739754725947957669783538961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK) = N3.frac (121361832273063320739754725947957669783538961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111925794848994967768631425115969496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1192207264934 : Int)-1) * 111925794848994967768631425115969496100000000 < (121361832273063320739754725947957669783538961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61391637167137911963726880403602317725780735 rfl
  have hInt18 : (121361832273063320739754725947957669783538961 : Int) * 1099511627776 ≤ (1192207264934 : Int) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50534157681857055804904544712367178374219264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK)) = N3.frac (1192207264934) 1099511627776 := root129_rup_cert (1192207264934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P00LogUp = N3.frac (596103632467) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1192207264934 : Int) * 549755813888 = (596103632467 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P00LogArgument / pow2z q11EdgeS003G038082P00LogK)) = q11EdgeS003G038082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P00LogY_exact : logCoordinate q11EdgeS003G038082P00LogDown = q11EdgeS003G038082P00LogY := by
  have hBridge1 : q11EdgeS003G038082P00LogDown = N3.frac (1192207264933) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1192207264933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (92695637157 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P00LogDown - (1 : Rat)) = N3.frac (92695637157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1192207264933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2291718892709 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P00LogDown + (1 : Rat)) = N3.frac (2291718892709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (92695637157 : Int) * 1099511627776 * (2291718892709 : Int) = (92695637157 : Int) * 1099511627776 * (2291718892709 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P00LogDown - (1 : Rat)) / (q11EdgeS003G038082P00LogDown + (1 : Rat))) = N3.frac (92695637157) (2291718892709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P00LogDown = ((q11EdgeS003G038082P00LogDown - (1 : Rat)) / (q11EdgeS003G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P00LogDown = N3.frac (92695637157) (2291718892709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt23 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92695637157 : Int) * 2291718892709 = (92695637157 : Int) * 2291718892709 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P00LogDown = q11EdgeS003G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P00LogH0 : Rat := ((1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972 : Rat) / 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385)
def q11EdgeS003G038082P00LogH1 : Rat := ((293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089 : Rat) / 878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755)
def q11EdgeS003G038082P00LogH2 : Rat := ((11167775214942992586065121642361427102865987442596231607620671978883242913632 : Rat) / 55773615682271161975552179209861239034647895513577169104062120465881762067785)
def q11EdgeS003G038082P00LogH3 : Rat := ((303802318888671974984981265667246480909478335297735 : Rat) / 2123909978661794710606704504938114790615470530601597)
def q11EdgeS003G038082P00LogH4 : Rat := ((57849062645524495378329332 : Rat) / 519945572836737140282509419)
def q11EdgeS003G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P00LogP1 : Rat := ((8592481147942199042649 : Rat) / 5251975483199365053358681)
def q11EdgeS003G038082P00LogP2 : Rat := ((73830732277742090631253701912774692120937201 : Rat) / 27583246476127204033853305258936555722278838059761)
def q11EdgeS003G038082P00LogP3 : Rat := ((634389175235266526747575983623573410528735878583032301110849685449 : Rat) / 144866534239665355780655010934704516973111416918382257413148364846446135241)
def q11EdgeS003G038082P00LogP4 : Rat := ((5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401 : Rat) / 760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121)
def q11EdgeS003G038082P00LogP5 : Rat := ((46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249 : Rat) / 3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401)
def q11EdgeS003G038082P00LogP6 : Rat := ((402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601 : Rat) / 20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081)
theorem q11EdgeS003G038082P00LogH6_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 6 0 = q11EdgeS003G038082P00LogH6 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P00LogH5_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 5 1 = q11EdgeS003G038082P00LogH5 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5251975483199365053358681 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH6)) = q11EdgeS003G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 5 0 q11EdgeS003G038082P00LogH6 q11EdgeS003G038082P00LogH5 q11EdgeS003G038082P00LogH6_exact hBridge32
theorem q11EdgeS003G038082P00LogH4_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 4 2 = q11EdgeS003G038082P00LogH4 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH4 = N3.frac (57849062645524495378329332) (519945572836737140282509419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57771730315193015586945491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (1 : Int) * (57771730315193015586945491 : Int) = (8592481147942199042649 : Int) * 5251975483199365053358681 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH5) = N3.frac (8592481147942199042649) (57771730315193015586945491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57771730315193015586945491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519945572836737140282509419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57771730315193015586945491 + (8592481147942199042649 : Int) * 9) * (519945572836737140282509419 : Int) = (57849062645524495378329332 : Int) * 9 * 57771730315193015586945491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH5)) = N3.frac (57849062645524495378329332) (519945572836737140282509419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519945572836737140282509419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519945572836737140282509419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57849062645524495378329332 : Int) * 519945572836737140282509419 = (57849062645524495378329332 : Int) * 519945572836737140282509419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH5)) = q11EdgeS003G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 4 1 q11EdgeS003G038082P00LogH5 q11EdgeS003G038082P00LogH4 q11EdgeS003G038082P00LogH5_exact hBridge32
theorem q11EdgeS003G038082P00LogH3_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 3 3 = q11EdgeS003G038082P00LogH3 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH3 = N3.frac (303802318888671974984981265667246480909478335297735) (2123909978661794710606704504938114790615470530601597) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH4 = N3.frac (57849062645524495378329332) (519945572836737140282509419) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519945572836737140282509419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303415711237399244372386357848302112945067218657371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (57849062645524495378329332 : Int) * (303415711237399244372386357848302112945067218657371 : Int) = (55229664467532944656415402706338280630159520052 : Int) * 5251975483199365053358681 * 519945572836737140282509419 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH4) = N3.frac (55229664467532944656415402706338280630159520052) (303415711237399244372386357848302112945067218657371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (303415711237399244372386357848302112945067218657371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2123909978661794710606704504938114790615470530601597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 303415711237399244372386357848302112945067218657371 + (55229664467532944656415402706338280630159520052 : Int) * 7) * (2123909978661794710606704504938114790615470530601597 : Int) = (303802318888671974984981265667246480909478335297735 : Int) * 7 * 303415711237399244372386357848302112945067218657371 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH4)) = N3.frac (303802318888671974984981265667246480909478335297735) (2123909978661794710606704504938114790615470530601597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2123909978661794710606704504938114790615470530601597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2123909978661794710606704504938114790615470530601597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303802318888671974984981265667246480909478335297735 : Int) * 2123909978661794710606704504938114790615470530601597 = (303802318888671974984981265667246480909478335297735 : Int) * 2123909978661794710606704504938114790615470530601597 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH4)) = q11EdgeS003G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 3 2 q11EdgeS003G038082P00LogH4 q11EdgeS003G038082P00LogH3 q11EdgeS003G038082P00LogH4_exact hBridge32
theorem q11EdgeS003G038082P00LogH2_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 2 4 = q11EdgeS003G038082P00LogH2 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH2 = N3.frac (11167775214942992586065121642361427102865987442596231607620671978883242913632) (55773615682271161975552179209861239034647895513577169104062120465881762067785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH3 = N3.frac (303802318888671974984981265667246480909478335297735) (2123909978661794710606704504938114790615470530601597) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2123909978661794710606704504938114790615470530601597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11154723136454232395110435841972247806929579102715433820812424093176352413557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (303802318888671974984981265667246480909478335297735 : Int) * (11154723136454232395110435841972247806929579102715433820812424093176352413557 : Int) = (2610415697752038190937160077835859187281667976159557361649577141378100015 : Int) * 5251975483199365053358681 * 2123909978661794710606704504938114790615470530601597 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH3) = N3.frac (2610415697752038190937160077835859187281667976159557361649577141378100015) (11154723136454232395110435841972247806929579102715433820812424093176352413557) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11154723136454232395110435841972247806929579102715433820812424093176352413557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (55773615682271161975552179209861239034647895513577169104062120465881762067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11154723136454232395110435841972247806929579102715433820812424093176352413557 + (2610415697752038190937160077835859187281667976159557361649577141378100015 : Int) * 5) * (55773615682271161975552179209861239034647895513577169104062120465881762067785 : Int) = (11167775214942992586065121642361427102865987442596231607620671978883242913632 : Int) * 5 * 11154723136454232395110435841972247806929579102715433820812424093176352413557 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH3)) = N3.frac (11167775214942992586065121642361427102865987442596231607620671978883242913632) (55773615682271161975552179209861239034647895513577169104062120465881762067785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (55773615682271161975552179209861239034647895513577169104062120465881762067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (55773615682271161975552179209861239034647895513577169104062120465881762067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11167775214942992586065121642361427102865987442596231607620671978883242913632 : Int) * 55773615682271161975552179209861239034647895513577169104062120465881762067785 = (11167775214942992586065121642361427102865987442596231607620671978883242913632 : Int) * 55773615682271161975552179209861239034647895513577169104062120465881762067785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH3)) = q11EdgeS003G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 2 3 q11EdgeS003G038082P00LogH3 q11EdgeS003G038082P00LogH2 q11EdgeS003G038082P00LogH3_exact hBridge32
theorem q11EdgeS003G038082P00LogH1_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 1 5 = q11EdgeS003G038082P00LogH1 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH1 = N3.frac (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089) (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH2 = N3.frac (11167775214942992586065121642361427102865987442596231607620671978883242913632) (55773615682271161975552179209861239034647895513577169104062120465881762067785) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (55773615682271161975552179209861239034647895513577169104062120465881762067785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (11167775214942992586065121642361427102865987442596231607620671978883242913632 : Int) * (292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585 : Int) = (95958897998853803591563850439953901290793493948012599834284350769780718200850161113276583791491168 : Int) * 5251975483199365053358681 * 55773615682271161975552179209861239034647895513577169104062120465881762067785 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH2) = N3.frac (95958897998853803591563850439953901290793493948012599834284350769780718200850161113276583791491168) (292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585 + (95958897998853803591563850439953901290793493948012599834284350769780718200850161113276583791491168 : Int) * 3) * (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 : Int) = (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089 : Int) * 3 * 292921662172671770320024448211573786802965850008813471366668648744530232110233211732355282417840191585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH2)) = N3.frac (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089) (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089 : Int) * 878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 = (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089 : Int) * 878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH2)) = q11EdgeS003G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 1 4 q11EdgeS003G038082P00LogH2 q11EdgeS003G038082P00LogH1 q11EdgeS003G038082P00LogH2_exact hBridge32
theorem q11EdgeS003G038082P00LogH0_exact : hsum (q11EdgeS003G038082P00LogY ^ 2) 0 6 = q11EdgeS003G038082P00LogH0 := by
  have hBridge1 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt2 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge6 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge8 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P00LogH0 = N3.frac (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972) (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P00LogH1 = N3.frac (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089) (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755) := rfl
  have hInt19 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8592481147942199042649 : Int) * (293209538866668331730799139762893648506838230490657509166171501796839574264835762215695112169214665089 : Int) * (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) = (839799145036224377971521048756482207877787780182320298747506342010976799101212167351966730652957808433684768073342320793587 : Int) * 5251975483199365053358681 * 878764986518015310960073344634721360408897550026440414100005946233590696330699635197065847253520574755 := rfl
  have hBridge23 : ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH1) = N3.frac (839799145036224377971521048756482207877787780182320298747506342010976799101212167351966730652957808433684768073342320793587) (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 + (839799145036224377971521048756482207877787780182320298747506342010976799101212167351966730652957808433684768073342320793587 : Int) * 1) * (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) = (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972 : Int) * 1 * 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH1)) = N3.frac (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972) (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972 : Int) * 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 = (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972 : Int) * 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P00LogY ^ 2) * q11EdgeS003G038082P00LogH1)) = q11EdgeS003G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 0 5 q11EdgeS003G038082P00LogH1 q11EdgeS003G038082P00LogH0 q11EdgeS003G038082P00LogH1_exact hBridge32
theorem q11EdgeS003G038082P00LogP0_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P00LogP0 := by
  have hBridge1 : q11EdgeS003G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P00LogP1_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P00LogP1 := by
  have hBridge1 : q11EdgeS003G038082P00LogP1 = N3.frac (8592481147942199042649) (5251975483199365053358681) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8592481147942199042649 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 1 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP0 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8592481147942199042649 : Int) * 5251975483199365053358681 = (8592481147942199042649 : Int) * 5251975483199365053358681 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP0 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 0 q11EdgeS003G038082P00LogP0 q11EdgeS003G038082P00LogP1 q11EdgeS003G038082P00LogP0_exact hBridge19
theorem q11EdgeS003G038082P00LogP2_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P00LogP2 := by
  have hBridge1 : q11EdgeS003G038082P00LogP2 = N3.frac (73830732277742090631253701912774692120937201) (27583246476127204033853305258936555722278838059761) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP1 = N3.frac (8592481147942199042649) (5251975483199365053358681) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27583246476127204033853305258936555722278838059761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8592481147942199042649 : Int) * (8592481147942199042649 : Int) * (27583246476127204033853305258936555722278838059761 : Int) = (73830732277742090631253701912774692120937201 : Int) * 5251975483199365053358681 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP1 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (73830732277742090631253701912774692120937201) (27583246476127204033853305258936555722278838059761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27583246476127204033853305258936555722278838059761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27583246476127204033853305258936555722278838059761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (73830732277742090631253701912774692120937201 : Int) * 27583246476127204033853305258936555722278838059761 = (73830732277742090631253701912774692120937201 : Int) * 27583246476127204033853305258936555722278838059761 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP1 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 1 q11EdgeS003G038082P00LogP1 q11EdgeS003G038082P00LogP2 q11EdgeS003G038082P00LogP1_exact hBridge19
theorem q11EdgeS003G038082P00LogP3_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P00LogP3 := by
  have hBridge1 : q11EdgeS003G038082P00LogP3 = N3.frac (634389175235266526747575983623573410528735878583032301110849685449) (144866534239665355780655010934704516973111416918382257413148364846446135241) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP2 = N3.frac (73830732277742090631253701912774692120937201) (27583246476127204033853305258936555722278838059761) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (27583246476127204033853305258936555722278838059761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144866534239665355780655010934704516973111416918382257413148364846446135241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73830732277742090631253701912774692120937201 : Int) * (8592481147942199042649 : Int) * (144866534239665355780655010934704516973111416918382257413148364846446135241 : Int) = (634389175235266526747575983623573410528735878583032301110849685449 : Int) * 27583246476127204033853305258936555722278838059761 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP2 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (634389175235266526747575983623573410528735878583032301110849685449) (144866534239665355780655010934704516973111416918382257413148364846446135241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144866534239665355780655010934704516973111416918382257413148364846446135241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144866534239665355780655010934704516973111416918382257413148364846446135241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (634389175235266526747575983623573410528735878583032301110849685449 : Int) * 144866534239665355780655010934704516973111416918382257413148364846446135241 = (634389175235266526747575983623573410528735878583032301110849685449 : Int) * 144866534239665355780655010934704516973111416918382257413148364846446135241 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP2 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 2 q11EdgeS003G038082P00LogP2 q11EdgeS003G038082P00LogP3 q11EdgeS003G038082P00LogP2_exact hBridge19
theorem q11EdgeS003G038082P00LogP4_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P00LogP4 := by
  have hBridge1 : q11EdgeS003G038082P00LogP4 = N3.frac (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401) (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP3 = N3.frac (634389175235266526747575983623573410528735878583032301110849685449) (144866534239665355780655010934704516973111416918382257413148364846446135241) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (144866534239665355780655010934704516973111416918382257413148364846446135241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (634389175235266526747575983623573410528735878583032301110849685449 : Int) * (8592481147942199042649 : Int) * (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 : Int) = (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401 : Int) * 144866534239665355780655010934704516973111416918382257413148364846446135241 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP3 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401) (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401 : Int) * 760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 = (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401 : Int) * 760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP3 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 3 q11EdgeS003G038082P00LogP3 q11EdgeS003G038082P00LogP4 q11EdgeS003G038082P00LogP3_exact hBridge19
theorem q11EdgeS003G038082P00LogP5_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P00LogP5 := by
  have hBridge1 : q11EdgeS003G038082P00LogP5 = N3.frac (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249) (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP4 = N3.frac (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401) (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5450977028667627794172274688079456718190169707855732923092114016133498802859990585714401 : Int) * (8592481147942199042649 : Int) * (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 : Int) = (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249 : Int) * 760835486162783819013050514835256589098612597425489536017321165570208395091514835668455279007377121 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP4 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249) (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249 : Int) * 3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 = (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249 : Int) * 3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP4 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 4 q11EdgeS003G038082P00LogP4 q11EdgeS003G038082P00LogP5 q11EdgeS003G038082P00LogP4_exact hBridge19
theorem q11EdgeS003G038082P00LogP6_exact : (q11EdgeS003G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P00LogP6 := by
  have hBridge1 : q11EdgeS003G038082P00LogP6 = N3.frac (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601) (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081) := rfl
  have hBridge2 : q11EdgeS003G038082P00LogP5 = N3.frac (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249) (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401) := rfl
  have hBridge3 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hInt4 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge8 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge10 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge9.trans hBridge8
  have hInt11 : (3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46837417356692575688550796263115018321538644387803692220200702202745162469564075900981948831943208397932488249 : Int) * (8592481147942199042649 : Int) * (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 : Int) = (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601 : Int) * 3995889320075010371781671956672728076529346618859488753782696074867928861581568603157853754251816725526957178048797446137401 * 5251975483199365053358681 := rfl
  have hBridge15 : (q11EdgeS003G038082P00LogP5 * (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601) (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601 : Int) * 20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 = (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601 : Int) * 20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 := rfl
  have hBridge19 : (q11EdgeS003G038082P00LogP5 * (q11EdgeS003G038082P00LogY ^ 2)) = q11EdgeS003G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00LogY ^ 2) 5 q11EdgeS003G038082P00LogP5 q11EdgeS003G038082P00LogP6 q11EdgeS003G038082P00LogP5_exact hBridge19
def q11EdgeS003G038082P00LogPositive : QI := ⟨((1613241600303 : Rat) / 1099511627776), ((1613241600305 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P00LogPositive_exact : logPos q11EdgeS003G038082P00LogArgument q11EdgeS003G038082P00LogK = q11EdgeS003G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P00LogArgument q11EdgeS003G038082P00LogK q11EdgeS003G038082P00LogDown q11EdgeS003G038082P00LogUp q11EdgeS003G038082P00LogY q11EdgeS003G038082P00LogH0 q11EdgeS003G038082P00LogP6 q11EdgeS003G038082P00LogPositive
    q11EdgeS003G038082P00LogDown_exact q11EdgeS003G038082P00LogUp_exact q11EdgeS003G038082P00LogY_exact q11EdgeS003G038082P00LogH0_exact q11EdgeS003G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00LogDown = N3.frac (1192207264933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P00LogUp = N3.frac (596103632467) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P00LogY = N3.frac (92695637157) (2291718892709) := rfl
  have hBridge7 : q11EdgeS003G038082P00LogH0 = N3.frac (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972) (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385) := rfl
  have hBridge8 : q11EdgeS003G038082P00LogP6 = N3.frac (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601) (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1192207264933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1192207264932 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2291718892709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2291718892708 rfl
  have hInt15 : (0 : Int) * 2291718892709 ≤ (92695637157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92695637157 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G038082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (92695637157 : Int) * (1539257187373915217513915224367756791671676236041085490505085495166163588508005124383125662117602397136312198316860359083692972 : Int) * (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) = (142682425732116806689150617236451828290820139850043946772276773723186377424043097999714869829188652067741011404252713961058732728102960604 : Int) * 2291718892709 * 1538417388228878993135943703319000309463798448260903170206337988824152611708903912215773695386949439327878513548787016762899385 := rfl
  have hBridge21 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0) = N3.frac (142682425732116806689150617236451828290820139850043946772276773723186377424043097999714869829188652067741011404252713961058732728102960604) (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (142682425732116806689150617236451828290820139850043946772276773723186377424043097999714869829188652067741011404252713961058732728102960604 : Int) * (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) = (285364851464233613378301234472903656581640279700087893544553547446372754848086195999429739658377304135482022808505427922117465456205921208 : Int) * 1 * 3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) = N3.frac (285364851464233613378301234472903656581640279700087893544553547446372754848086195999429739658377304135482022808505427922117465456205921208) (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48094729400543858669935657883494269481356475029658441067382551989541765173056353517152860125423901289166479730303403189190066803474218969499557137484862255061429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (92695637157 : Int) * (402449625655681700672370661609412378649694002907268387737911001734869731079245321066203671040058253842414173801201029062142242331601 : Int) * (48094729400543858669935657883494269481356475029658441067382551989541765173056353517152860125423901289166479730303403189190066803474218969499557137484862255061429 : Int) = (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 2291718892709 * 20986312742612134881080194129153433641889570187982172380722858644396626283158966724786746976622688539908843913962914110405806568354851312425262128081 := rfl
  have hBridge31 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) = N3.frac (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357) (48094729400543858669935657883494269481356475029658441067382551989541765173056353517152860125423901289166479730303403189190066803474218969499557137484862255061429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2291718892709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (92695637157 : Int) * (92695637157 : Int) * (5251975483199365053358681 : Int) = (8592481147942199042649 : Int) * 2291718892709 * 2291718892709 := rfl
  have hBridge36 : (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) = N3.frac (8592481147942199042649) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G038082P00LogY ^ 2) = (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogY) := pow_two q11EdgeS003G038082P00LogY
  have hBridge38 : (q11EdgeS003G038082P00LogY ^ 2) = N3.frac (8592481147942199042649) (5251975483199365053358681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5251975483199365053358681 - (8592481147942199042649 : Int) * 1) * (5251975483199365053358681 : Int) = (5243383002051422854316032 : Int) * 1 * 5251975483199365053358681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2)) = N3.frac (5243383002051422854316032) (5251975483199365053358681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48094729400543858669935657883494269481356475029658441067382551989541765173056353517152860125423901289166479730303403189190066803474218969499557137484862255061429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5251975483199365053358681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48016044140680876283249869805642131657808538156500743887819766039175691603036561142349268604960964234902559904275382868946339463199873617159072075166779743141888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5243383002051422854316032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 5251975483199365053358681 * (48016044140680876283249869805642131657808538156500743887819766039175691603036561142349268604960964234902559904275382868946339463199873617159072075166779743141888 : Int) = (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 48094729400543858669935657883494269481356475029658441067382551989541765173056353517152860125423901289166479730303403189190066803474218969499557137484862255061429 * (5243383002051422854316032 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))) = N3.frac (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357) (48016044140680876283249869805642131657808538156500743887819766039175691603036561142349268604960964234902559904275382868946339463199873617159072075166779743141888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48016044140680876283249869805642131657808538156500743887819766039175691603036561142349268604960964234902559904275382868946339463199873617159072075166779743141888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * (24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 : Int) = (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 1 * 48016044140680876283249869805642131657808538156500743887819766039175691603036561142349268604960964234902559904275382868946339463199873617159072075166779743141888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2)))) = N3.frac (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357) (24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G038082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G038082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G038082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((596103632467 : Int) * 1099511627776 - (1192207264933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1192207264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1192207264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1192207264933 : Int) = (1 : Int) * 1099511627776 * (1192207264933 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) / q11EdgeS003G038082P00LogDown) = N3.frac (1) (1192207264933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((285364851464233613378301234472903656581640279700087893544553547446372754848086195999429739658377304135482022808505427922117465456205921208 : Int) * 24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 - (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965) * (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) = (748138605775245792901743019872138066188514420969809506939835034895243721740911050481532039745434876290214845987549169652330253753252804241583346257041069865735883 : Int) * 3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 * 24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) = N3.frac (748138605775245792901743019872138066188514420969809506939835034895243721740911050481532039745434876290214845987549169652330253753252804241583346257041069865735883) (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G038082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((748138605775245792901743019872138066188514420969809506939835034895243721740911050481532039745434876290214845987549169652330253753252804241583346257041069865735883 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) * (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Int) = (1293352133618436419483732843469958046379989613877518397710149795909386949489562363082711059409653768748775948368531474066765708690732467431100669985556009620922596960843202596571 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogK : Rat) * L2.lo)) = N3.frac (1293352133618436419483732843469958046379989613877518397710149795909386949489562363082711059409653768748775948368531474066765708690732467431100669985556009620922596960843202596571) (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((285364851464233613378301234472903656581640279700087893544553547446372754848086195999429739658377304135482022808505427922117465456205921208 : Int) * 24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 + (37305324473749549141010753783558119507296328902571053587769786229973882106783890294942783866190628710319425311590066040759349300292451970898357 : Int) * 3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965) * (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) = (748138605775245821626842864659290904766794834309561527558008289874954984323646447561421261969030403396158422954333276598287743677603655626282307482229087457470773 : Int) * 3525620193476158336805855715277980197405204513369629439961536654801889040220759701939211031875908830385854124264099036105947200184577083965 * 24008022070340438141624934902821065828904269078250371943909883019587845801518280571174634302480482117451279952137691434473169731599936808579536037583389871570944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) = N3.frac (748138605775245821626842864659290904766794834309561527558008289874954984323646447561421261969030403396158422954333276598287743677603655626282307482229087457470773) (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1192207264933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((748138605775245821626842864659290904766794834309561527558008289874954984323646447561421261969030403396158422954333276598287743677603655626282307482229087457470773 : Int) * 1192207264933 + (1 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) * (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) = (748138605782998742422540678476787943306782603907918508009906736315543065183949477212246985637563456407076537236207122114955148696217500831220815636710096613894453 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 * 1192207264933 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) / q11EdgeS003G038082P00LogDown)) = N3.frac (748138605782998742422540678476787943306782603907918508009906736315543065183949477212246985637563456407076537236207122114955148696217500831220815636710096613894453) (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G038082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((748138605782998742422540678476787943306782603907918508009906736315543065183949477212246985637563456407076537236207122114955148696217500831220815636710096613894453 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440) * (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Int) = (1293352133619175798368933709749446802034068992273865560124541121727501433307602165315052595660654903254683594515455294914569051558212814014865872514795757439942373567301791215909 : Int) * 9243088497081068684525599937586110344128143595126393198405304962541320633584538019902234206454985615218742781573011202272170346665975671303121374469605100554813440 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) / q11EdgeS003G038082P00LogDown)) + ((q11EdgeS003G038082P00LogK : Rat) * L2.hi)) = N3.frac (1293352133619175798368933709749446802034068992273865560124541121727501433307602165315052595660654903254683594515455294914569051558212814014865872514795757439942373567301791215909) (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1613241600303 : Int) * 881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 ≤ (1293352133618436419483732843469958046379989613877518397710149795909386949489562363082711059409653768748775948368531474066765708690732467431100669985556009620922596960843202596571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488349126913512107175836427976538809188842271668297064230366525088798534694916848672667338160266580404495394284976859989406942722600885293728633452731858485900220460730045956096 rfl
  have hInt114 : (1293352133618436419483732843469958046379989613877518397710149795909386949489562363082711059409653768748775948368531474066765708690732467431100669985556009620922596960843202596571 : Int) * 1099511627776 < ((1613241600303 : Int)+1) * 881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393140483480113980444479117829021335629286657005103166025266348688716937105366394497330278269537803371095767592942451750721607488921757919841138740185498058099779539269954043903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogK : Rat) * L2.lo))) = N3.frac (1613241600303) 1099511627776 := root129_rdn_cert (1613241600303 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1613241600305 : Int)-1) * 881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 < (1293352133619175798368933709749446802034068992273865560124541121727501433307602165315052595660654903254683594515455294914569051558212814014865872514795757439942373567301791215909 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 419815198130294739241511572476519579652630381640949732504564661206237408933594680817439631943699699957728947844715418406833720515396809990866221509994931245068348044602857488383 rfl
  have hInt118 : (1293352133619175798368933709749446802034068992273865560124541121727501433307602165315052595660654903254683594515455294914569051558212814014865872514795757439942373567301791215909 : Int) * 1099511627776 ≤ (1613241600305 : Int) * 881489610393626087620315545805560144818128928673400230255632873777515471800283243169997616429804383775591161877919311740128550211522643213569772192917356544000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 461674412263331348378803973329040565165498547032450497751068212571278062866688562352557984486104683817862214033203893333294829696125833222703550682922425298931651955397142511616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) / q11EdgeS003G038082P00LogDown)) + ((q11EdgeS003G038082P00LogK : Rat) * L2.hi))) = N3.frac (1613241600305) 1099511627776 := root129_rup_cert (1613241600305 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G038082P00LogPositive.lo = N3.frac (1613241600303) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G038082P00LogPositive.hi = N3.frac (1613241600305) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1613241600303 : Int) * 1099511627776 = (1613241600303 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogK : Rat) * L2.lo))) = q11EdgeS003G038082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1613241600305 : Int) * 1099511627776 = (1613241600305 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P00LogY * q11EdgeS003G038082P00LogP6) / ((1 : Rat) - (q11EdgeS003G038082P00LogY ^ 2))))) + ((q11EdgeS003G038082P00LogUp - q11EdgeS003G038082P00LogDown) / q11EdgeS003G038082P00LogDown)) + ((q11EdgeS003G038082P00LogK : Rat) * L2.hi))) = q11EdgeS003G038082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G038082P00LogValue : QI := ⟨((1613241600303 : Rat) / 1099511627776), ((1613241600305 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P00LogValue_exact : logI q11EdgeS003G038082P00LogArgument = q11EdgeS003G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P00LogArgument q11EdgeS003G038082P00LogK q11EdgeS003G038082P00LogPositive q11EdgeS003G038082P00LogValue q11EdgeS003G038082P00LogK_exact q11EdgeS003G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00LogArgument = N3.frac (121361832273063320739754725947957669783538961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (121361832273063320739754725947957669783538961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121361832273063320739754725947957669783538960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P00LogPositive.lo = N3.frac (1613241600303) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P00LogPositive.hi = N3.frac (1613241600305) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P00LogValue.lo = N3.frac (1613241600303) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P00LogValue.hi = N3.frac (1613241600305) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1613241600303 : Int) * 1099511627776 = (1613241600303 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P00LogPositive.lo = q11EdgeS003G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1613241600305 : Int) * 1099511627776 = (1613241600305 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P00LogPositive.hi = q11EdgeS003G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P00AtanMagnitude : Rat := ((10666042290216522299031 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082P00AtanReduced : Rat := ((2756333458850000000000 : Rat) / 10666042290216522299031)
def q11EdgeS003G038082P00AtanRatio : Rat := ((359291545183477700969 : Rat) / 45420502619716089196124)
def q11EdgeS003G038082P00AtanDown : Rat := ((4348754515 : Rat) / 549755813888)
def q11EdgeS003G038082P00AtanUp : Rat := ((8697509031 : Rat) / 1099511627776)
def q11EdgeS003G038082P00AtanIndex : Nat := 1
theorem q11EdgeS003G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P00AtanArgument = q11EdgeS003G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P00AtanArgument = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (10666042290216522299031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10666042290216522299031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P00AtanMagnitude = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10666042290216522299031 : Int) * 2756333458850000000000 = (10666042290216522299031 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P00AtanArgument = q11EdgeS003G038082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P00AtanMagnitude = q11EdgeS003G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P00AtanMagnitude = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (10666042290216522299031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7909708831366522299030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (10666042290216522299031 : Int) = (2756333458850000000000 : Int) * 1 * (10666042290216522299031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P00AtanMagnitude) = N3.frac (2756333458850000000000) (10666042290216522299031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P00AtanReduced = N3.frac (2756333458850000000000) (10666042290216522299031) := rfl
  have hInt14 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 10666042290216522299031 = (2756333458850000000000 : Int) * 10666042290216522299031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P00AtanMagnitude) = q11EdgeS003G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P00AtanIndex_exact : atIdx q11EdgeS003G038082P00AtanReduced = q11EdgeS003G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P00AtanReduced = N3.frac (2756333458850000000000) (10666042290216522299031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (10666042290216522299031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10666042290216522299030 rfl
  have hInt12 : (1 : Int) * 10666042290216522299031 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11384625380583477700969 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (10666042290216522299031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10666042290216522299030 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 10666042290216522299031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9947459199849566897092 rfl
  have hBridge25 : q11EdgeS003G038082P00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P00AtanIndex]
theorem q11EdgeS003G038082P00AtanRatio_exact : (q11EdgeS003G038082P00AtanReduced - (q11EdgeS003G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P00AtanReduced * ((q11EdgeS003G038082P00AtanIndex : Rat) / 4)) = q11EdgeS003G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P00AtanReduced = N3.frac (2756333458850000000000) (10666042290216522299031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42664169160866089196124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 10666042290216522299031) * (42664169160866089196124 : Int) = (359291545183477700969 : Int) * 10666042290216522299031 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P00AtanReduced - ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (359291545183477700969) (42664169160866089196124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (10666042290216522299031 : Int) = (689083364712500000000 : Int) * 10666042290216522299031 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P00AtanReduced * ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (10666042290216522299031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 10666042290216522299031 + (689083364712500000000 : Int) * 1) * (10666042290216522299031 : Int) = (11355125654929022299031 : Int) * 1 * 10666042290216522299031 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P00AtanReduced * ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (11355125654929022299031) (10666042290216522299031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (42664169160866089196124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10666042290216522299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (45420502619716089196124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11355125654929022299031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (359291545183477700969 : Int) * 10666042290216522299031 * (45420502619716089196124 : Int) = (359291545183477700969 : Int) * 42664169160866089196124 * (11355125654929022299031 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P00AtanReduced - ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P00AtanReduced * ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (359291545183477700969) (45420502619716089196124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P00AtanRatio = N3.frac (359291545183477700969) (45420502619716089196124) := rfl
  have hInt35 : (45420502619716089196124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (45420502619716089196124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (359291545183477700969 : Int) * 45420502619716089196124 = (359291545183477700969 : Int) * 45420502619716089196124 := rfl
  have hBridge38 : ((q11EdgeS003G038082P00AtanReduced - ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P00AtanReduced * ((q11EdgeS003G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P00AtanDown_exact : rdn q11EdgeS003G038082P00AtanRatio = q11EdgeS003G038082P00AtanDown := by
  have hBridge1 : q11EdgeS003G038082P00AtanRatio = N3.frac (359291545183477700969) (45420502619716089196124) := rfl
  have hInt2 : 0 < (45420502619716089196124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (8697509030 : Int) * 45420502619716089196124 ≤ (359291545183477700969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8720477753449431515224 rfl
  have hInt4 : (359291545183477700969 : Int) * 1099511627776 < ((8697509030 : Int)+1) * 45420502619716089196124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36700024866266657680899 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P00AtanRatio) = N3.frac (8697509030) 1099511627776 := root129_rdn_cert (8697509030 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8697509030 : Int) * 549755813888 = (4348754515 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P00AtanRatio) = q11EdgeS003G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P00AtanUp_exact : rup q11EdgeS003G038082P00AtanRatio = q11EdgeS003G038082P00AtanUp := by
  have hBridge1 : q11EdgeS003G038082P00AtanRatio = N3.frac (359291545183477700969) (45420502619716089196124) := rfl
  have hInt2 : 0 < (45420502619716089196124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((8697509031 : Int)-1) * 45420502619716089196124 < (359291545183477700969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8720477753449431515223 rfl
  have hInt4 : (359291545183477700969 : Int) * 1099511627776 ≤ (8697509031 : Int) * 45420502619716089196124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36700024866266657680900 rfl
  have hBridge5 : (rup q11EdgeS003G038082P00AtanRatio) = N3.frac (8697509031) 1099511627776 := root129_rup_cert (8697509031 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P00AtanUp = N3.frac (8697509031) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8697509031 : Int) * 1099511627776 = (8697509031 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P00AtanRatio) = q11EdgeS003G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P00AtanH0 : Rat := ((249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751 : Rat) / (99 * 2 ^ 390))
def q11EdgeS003G038082P00AtanH1 : Rat := ((275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073 : Rat) / (99 * 2 ^ 312))
def q11EdgeS003G038082P00AtanH2 : Rat := ((2732969402861968270341924920364362505761006306554675110579412785090972091 : Rat) / (495 * 2 ^ 234))
def q11EdgeS003G038082P00AtanH3 : Rat := ((9042601294595500207968253932156655444556497544239 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G038082P00AtanH4 : Rat := ((3324375798947744634474959 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P00AtanP1 : Rat := ((18911665831732885225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G038082P00AtanP2 : Rat := ((357651104531133081496891614703023300625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G038082P00AtanP3 : Rat := ((6763778173242955983274301470427375714668891984233795765625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G038082P00AtanP4 : Rat := ((127914312572339482218672867394141540939974888113668712798568678721669125390625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G038082P00AtanP5 : Rat := ((2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G038082P00AtanP6 : Rat := ((45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G038082P00AtanH6_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 6 0 = q11EdgeS003G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P00AtanH5_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 5 1 = q11EdgeS003G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18911665831732885225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH6)) = q11EdgeS003G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 5 0 q11EdgeS003G038082P00AtanH6 q11EdgeS003G038082P00AtanH5 q11EdgeS003G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d898601aaab51233 : q11EdgeS003G038082P00AtanH4 = N3.frac (3324375798947744634474959) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanH4_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 4 2 = q11EdgeS003G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH4 = N3.frac (3324375798947744634474959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d898601aaab51233
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18911665831732885225 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-18911665831732885225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH5) = N3.frac (-18911665831732885225) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-18911665831732885225 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324375798947744634474959 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH5)) = N3.frac (3324375798947744634474959) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324375798947744634474959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324375798947744634474959 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH5)) = q11EdgeS003G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 4 1 q11EdgeS003G038082P00AtanH5 q11EdgeS003G038082P00AtanH4 q11EdgeS003G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f573b5cc9a58724a : q11EdgeS003G038082P00AtanH3 = N3.frac (9042601294595500207968253932156655444556497544239) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanH3_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 3 3 = q11EdgeS003G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH3 = N3.frac (9042601294595500207968253932156655444556497544239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f573b5cc9a58724a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH4 = N3.frac (3324375798947744634474959) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d898601aaab51233
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18911665831732885225 : Int) * (3324375798947744634474959 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-62869484208799773863710039335105652083580775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH4) = N3.frac (-62869484208799773863710039335105652083580775) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-62869484208799773863710039335105652083580775 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042601294595500207968253932156655444556497544239 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH4)) = N3.frac (9042601294595500207968253932156655444556497544239) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042601294595500207968253932156655444556497544239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042601294595500207968253932156655444556497544239 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH4)) = q11EdgeS003G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 3 2 q11EdgeS003G038082P00AtanH4 q11EdgeS003G038082P00AtanH3 q11EdgeS003G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1c17b9936d229ac4 : q11EdgeS003G038082P00AtanH2 = N3.frac (2732969402861968270341924920364362505761006306554675110579412785090972091) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanH2_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 2 4 = q11EdgeS003G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH2 = N3.frac (2732969402861968270341924920364362505761006306554675110579412785090972091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c17b9936d229ac4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH3 = N3.frac (9042601294595500207968253932156655444556497544239) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f573b5cc9a58724a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18911665831732885225 : Int) * (9042601294595500207968253932156655444556497544239 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-24430093418997896447680219467914681926569284959593052989361506709825 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH3) = N3.frac (-24430093418997896447680219467914681926569284959593052989361506709825) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-24430093418997896447680219467914681926569284959593052989361506709825 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2732969402861968270341924920364362505761006306554675110579412785090972091 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH3)) = N3.frac (2732969402861968270341924920364362505761006306554675110579412785090972091) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2732969402861968270341924920364362505761006306554675110579412785090972091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2732969402861968270341924920364362505761006306554675110579412785090972091 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH3)) = q11EdgeS003G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 2 3 q11EdgeS003G038082P00AtanH3 q11EdgeS003G038082P00AtanH2 q11EdgeS003G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cae54a9ced9e156f : q11EdgeS003G038082P00AtanH1 = N3.frac (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073) (((99 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanH1_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 1 5 = q11EdgeS003G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH1 = N3.frac (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cae54a9ced9e156f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH2 = N3.frac (2732969402861968270341924920364362505761006306554675110579412785090972091) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1c17b9936d229ac4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18911665831732885225 : Int) * (2732969402861968270341924920364362505761006306554675110579412785090972091 : Int) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (-10337000815055222368673232292594902588498461303372355905051313884613675187861719269476251095 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH2) = N3.frac (-10337000815055222368673232292594902588498461303372355905051313884613675187861719269476251095) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 312 : Nat) : Int) + (-10337000815055222368673232292594902588498461303372355905051313884613675187861719269476251095 : Int) * 3) * (((99 * 2 ^ 312 : Nat) : Int) : Int) = (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073 : Int) * 3 * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH2)) = N3.frac (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073) (((99 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073 : Int) * ((99 * 2 ^ 312 : Nat) : Int) = (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073 : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH2)) = q11EdgeS003G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 1 4 q11EdgeS003G038082P00AtanH2 q11EdgeS003G038082P00AtanH1 q11EdgeS003G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a565698310a732c : q11EdgeS003G038082P00AtanH0 = N3.frac (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751) (((99 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanH0_exact : hsum (-q11EdgeS003G038082P00AtanDown ^ 2) 0 6 = q11EdgeS003G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge8 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (-18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P00AtanH0 = N3.frac (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a565698310a732c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P00AtanH1 = N3.frac (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073) (((99 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cae54a9ced9e156f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18911665831732885225 : Int) * (275331741848364760086364593578626232370416381373733898770080780944448397851222834182127980268073 : Int) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (-5206981894705219182123994616467074065236774656370003107263324407587158551196312471329211518659464930111225240921425 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH1) = N3.frac (-5206981894705219182123994616467074065236774656370003107263324407587158551196312471329211518659464930111225240921425) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 390 : Nat) : Int) + (-5206981894705219182123994616467074065236774656370003107263324407587158551196312471329211518659464930111225240921425 : Int) * 1) * (((99 * 2 ^ 390 : Nat) : Int) : Int) = (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751 : Int) * 1 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH1)) = N3.frac (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751) (((99 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) = (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751 : Int) * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P00AtanDown ^ 2)) * q11EdgeS003G038082P00AtanH1)) = q11EdgeS003G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P00AtanDown ^ 2) 0 5 q11EdgeS003G038082P00AtanH1 q11EdgeS003G038082P00AtanH0 q11EdgeS003G038082P00AtanH1_exact hBridge33
theorem q11EdgeS003G038082P00AtanP0_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a94f1684bee7bd76 : q11EdgeS003G038082P00AtanP1 = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP1_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP1 = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a94f1684bee7bd76
  have hBridge2 : q11EdgeS003G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP0 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18911665831732885225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (18911665831732885225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP0 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 0 q11EdgeS003G038082P00AtanP0 q11EdgeS003G038082P00AtanP1 q11EdgeS003G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3c78decff4b50dc9 : q11EdgeS003G038082P00AtanP2 = N3.frac (357651104531133081496891614703023300625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP2_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP2 = N3.frac (357651104531133081496891614703023300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c78decff4b50dc9
  have hBridge2 : q11EdgeS003G038082P00AtanP1 = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_a94f1684bee7bd76
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18911665831732885225 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (357651104531133081496891614703023300625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP1 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (357651104531133081496891614703023300625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (357651104531133081496891614703023300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (357651104531133081496891614703023300625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP1 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 1 q11EdgeS003G038082P00AtanP1 q11EdgeS003G038082P00AtanP2 q11EdgeS003G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03bd6bc5d3ad6664 : q11EdgeS003G038082P00AtanP3 = N3.frac (6763778173242955983274301470427375714668891984233795765625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP3_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP3 = N3.frac (6763778173242955983274301470427375714668891984233795765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03bd6bc5d3ad6664
  have hBridge2 : q11EdgeS003G038082P00AtanP2 = N3.frac (357651104531133081496891614703023300625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3c78decff4b50dc9
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (357651104531133081496891614703023300625 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (6763778173242955983274301470427375714668891984233795765625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP2 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (6763778173242955983274301470427375714668891984233795765625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6763778173242955983274301470427375714668891984233795765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (6763778173242955983274301470427375714668891984233795765625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP2 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 2 q11EdgeS003G038082P00AtanP2 q11EdgeS003G038082P00AtanP3 q11EdgeS003G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f5b26d69a7075fba : q11EdgeS003G038082P00AtanP4 = N3.frac (127914312572339482218672867394141540939974888113668712798568678721669125390625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP4_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP4 = N3.frac (127914312572339482218672867394141540939974888113668712798568678721669125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f5b26d69a7075fba
  have hBridge2 : q11EdgeS003G038082P00AtanP3 = N3.frac (6763778173242955983274301470427375714668891984233795765625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_03bd6bc5d3ad6664
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6763778173242955983274301470427375714668891984233795765625 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (127914312572339482218672867394141540939974888113668712798568678721669125390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP3 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (127914312572339482218672867394141540939974888113668712798568678721669125390625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127914312572339482218672867394141540939974888113668712798568678721669125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (127914312572339482218672867394141540939974888113668712798568678721669125390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP3 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 3 q11EdgeS003G038082P00AtanP3 q11EdgeS003G038082P00AtanP4 q11EdgeS003G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5ccc8ac4a8ff4b45 : q11EdgeS003G038082P00AtanP5 = N3.frac (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP5_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP5 = N3.frac (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ccc8ac4a8ff4b45
  have hBridge2 : q11EdgeS003G038082P00AtanP4 = N3.frac (127914312572339482218672867394141540939974888113668712798568678721669125390625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f5b26d69a7075fba
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127914312572339482218672867394141540939974888113668712798568678721669125390625 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP4 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP4 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 4 q11EdgeS003G038082P00AtanP4 q11EdgeS003G038082P00AtanP5 q11EdgeS003G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1cc2c7582fa1a6bb : q11EdgeS003G038082P00AtanP6 = N3.frac (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanP6_exact : (q11EdgeS003G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P00AtanP6 = N3.frac (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1cc2c7582fa1a6bb
  have hBridge2 : q11EdgeS003G038082P00AtanP5 = N3.frac (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5ccc8ac4a8ff4b45
  have hBridge3 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4348754515 : Int) * (4348754515 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (18911665831732885225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P00AtanDown ^ 2) = (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanDown) := pow_two q11EdgeS003G038082P00AtanDown
  have hBridge10 : (q11EdgeS003G038082P00AtanDown ^ 2) = N3.frac (18911665831732885225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2419072734463912811357407086666796152993761300450956847255979587242246143720420529571836416015625 : Int) * (18911665831732885225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P00AtanP5 * (q11EdgeS003G038082P00AtanDown ^ 2)) = N3.frac (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P00AtanP5 * (q11EdgeS003G038082P00AtanDown ^ 2)) = q11EdgeS003G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P00AtanDown ^ 2) 5 q11EdgeS003G038082P00AtanP5 q11EdgeS003G038082P00AtanP6 q11EdgeS003G038082P00AtanP5_exact hBridge19
def q11EdgeS003G038082P00AtanSeries : QI := ⟨((4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455 : Rat) / (1287 * 2 ^ 507)), ((4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041 : Rat) / (1287 * 2 ^ 507))⟩
def q11EdgeS003G038082P00AtanShifted : QI := ⟨((65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971 : Rat) / (613689422607421875 * 2 ^ 507)), ((65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G038082P00AtanPositive : QI := ⟨((338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Rat) / (613689422607421875 * 2 ^ 507)), ((338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Rat) / (613689422607421875 * 2 ^ 507))⟩
def q11EdgeS003G038082P00AtanValue : QI := ⟨((1449054609887 : Rat) / 1099511627776), ((1449054609889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e39b76b6c008871a : q11EdgeS003G038082P00AtanSeries.lo = N3.frac (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_93066bf82bb0bcdc : q11EdgeS003G038082P00AtanSeries.hi = N3.frac (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041) (((1287 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanSeries_exact : atser q11EdgeS003G038082P00AtanRatio = q11EdgeS003G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P00AtanRatio q11EdgeS003G038082P00AtanDown q11EdgeS003G038082P00AtanUp q11EdgeS003G038082P00AtanH0 q11EdgeS003G038082P00AtanP6 q11EdgeS003G038082P00AtanSeries
    q11EdgeS003G038082P00AtanDown_exact q11EdgeS003G038082P00AtanUp_exact q11EdgeS003G038082P00AtanH0_exact q11EdgeS003G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00AtanDown = N3.frac (4348754515) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082P00AtanUp = N3.frac (8697509031) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P00AtanH0 = N3.frac (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751) (((99 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6a565698310a732c
  have hBridge7 : q11EdgeS003G038082P00AtanP6 = N3.frac (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1cc2c7582fa1a6bb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (4348754515 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4348754515 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (4348754515 : Int) * (249645904278460715069817874079893469994919991243012700085013123684893305985655130121449461779432166035220683721343064751 : Int) * (((99 * 2 ^ 429 : Nat) : Int) : Int) = (1085648753382213851909999020132638198359425338981811941697041705458933201698394272348565845257625566181895597354577654699848600765 : Int) * 549755813888 * ((99 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) = N3.frac (1085648753382213851909999020132638198359425338981811941697041705458933201698394272348565845257625566181895597354577654699848600765) (((99 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4348754515 : Int) * (45748695176837818682399974324805760336942753340524452673783687380949159148280432840600546545594070960024179931640625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) = N3.frac (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat)) = N3.frac (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((1085648753382213851909999020132638198359425338981811941697041705458933201698394272348565845257625566181895597354577654699848600765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) - ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat))) = N3.frac (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((1085648753382213851909999020132638198359425338981811941697041705458933201698394272348565845257625566181895597354577654699848600765 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (198949844705632187417838239380883126763287719886137046033020632631251180831538086801715902101619869444635536986894559326171875 : Int) * ((99 * 2 ^ 429 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4265523629237628219363002354248465399057049767438274395425289353445630468929801855236202453335859078977890740058106541919614100549968057411657385003445705 : Int) * ((99 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) + ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat))) = N3.frac (4265523629237628219363002354248465399057049767438274395425289353445630468929801855236202453335859078977890740058106541919614100549968057411657385003445705) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8697509031 : Int) * 549755813888 - (4348754515 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G038082P00AtanUp - q11EdgeS003G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((4265523629237628219363002354248465399057049767438274395425289353445630468929801855236202453335859078977890740058106541919614100549968057411657385003445705 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 507 : Nat) : Int)) * (((1287 * 2 ^ 507 : Nat) : Int) : Int) = (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) + ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P00AtanUp - q11EdgeS003G038082P00AtanDown)) = N3.frac (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041) (((1287 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P00AtanSeries.lo = N3.frac (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e39b76b6c008871a
  have hBridge52 : q11EdgeS003G038082P00AtanSeries.hi = N3.frac (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93066bf82bb0bcdc
  have hInt53 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) - ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat))) = q11EdgeS003G038082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) = (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanH0) + ((q11EdgeS003G038082P00AtanDown * q11EdgeS003G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P00AtanUp - q11EdgeS003G038082P00AtanDown)) = q11EdgeS003G038082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3ca3abdde42011a5 : q11EdgeS003G038082P00AtanShifted.lo = N3.frac (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46ac0669465b4f61 : q11EdgeS003G038082P00AtanShifted.hi = N3.frac (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanShifted_exact : atanS q11EdgeS003G038082P00AtanReduced = q11EdgeS003G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P00AtanReduced q11EdgeS003G038082P00AtanRatio q11EdgeS003G038082P00AtanIndex q11EdgeS003G038082P00AtanSeries q11EdgeS003G038082P00AtanShifted
    q11EdgeS003G038082P00AtanIndex_exact q11EdgeS003G038082P00AtanRatio_exact q11EdgeS003G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P00AtanSeries.lo = N3.frac (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e39b76b6c008871a
  have hBridge9 : q11EdgeS003G038082P00AtanSeries.hi = N3.frac (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041) (((1287 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_93066bf82bb0bcdc
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (4265523629237628219363002314856396147341876658706302998010430254314661931474666740698117192348125274333349553318357925798879950512131734006534638421414455 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P00AtanSeries.lo) = N3.frac (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((1287 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((1287 * 2 ^ 507 : Nat) : Int) + (4265523629728068940097460606419866233376361905560643268668675324045695777406102322504395611672630801956737684257654547333829227950656722536076821427908041 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P00AtanSeries.hi) = N3.frac (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P00AtanShifted.lo = N3.frac (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ca3abdde42011a5
  have hBridge21 : q11EdgeS003G038082P00AtanShifted.hi = N3.frac (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46ac0669465b4f61
  have hInt22 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P00AtanSeries.lo) = q11EdgeS003G038082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P00AtanSeries.hi) = q11EdgeS003G038082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b32e5f59ca871a8d : q11EdgeS003G038082P00AtanPositive.lo = N3.frac (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5e4ad519e8d8089 : q11EdgeS003G038082P00AtanPositive.hi = N3.frac (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P00AtanPositive_exact : atanP q11EdgeS003G038082P00AtanMagnitude = q11EdgeS003G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P00AtanMagnitude q11EdgeS003G038082P00AtanReduced q11EdgeS003G038082P00AtanShifted q11EdgeS003G038082P00AtanPositive
    q11EdgeS003G038082P00AtanReduced_exact q11EdgeS003G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00AtanMagnitude = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (10666042290216522299031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7909708831366522299030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P00AtanShifted.lo = N3.frac (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3ca3abdde42011a5
  have hBridge24 : q11EdgeS003G038082P00AtanShifted.hi = N3.frac (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_46ac0669465b4f61
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (65025858994190793462053663224661719899696288230068013821076401616885598937075922021086385410004343002772864580973032777430109244749973632987251703635315505913686836817757 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P00AtanShifted.hi) = N3.frac (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) - (65025858993956933101997287319659017310550880132492099906139684317460028216283116084542135010656300294104208758792238578440352558047531244335837304032816717928807220727971 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) = (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P00AtanShifted.lo) = N3.frac (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P00AtanPositive.lo = N3.frac (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b32e5f59ca871a8d
  have hBridge46 : q11EdgeS003G038082P00AtanPositive.hi = N3.frac (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5e4ad519e8d8089
  have hInt47 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P00AtanShifted.hi) = q11EdgeS003G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) = (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P00AtanShifted.lo) = q11EdgeS003G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P00AtanValue_exact : atanI q11EdgeS003G038082P00AtanArgument = q11EdgeS003G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P00AtanArgument q11EdgeS003G038082P00AtanMagnitude q11EdgeS003G038082P00AtanPositive q11EdgeS003G038082P00AtanValue
    q11EdgeS003G038082P00AtanMagnitude_exact q11EdgeS003G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00AtanArgument = N3.frac (10666042290216522299031) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (10666042290216522299031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10666042290216522299031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P00AtanPositive.lo = N3.frac (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b32e5f59ca871a8d
  have hBridge10 : q11EdgeS003G038082P00AtanPositive.hi = N3.frac (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509) (((613689422607421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f5e4ad519e8d8089
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1449054609887 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) ≤ (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15289347303454407275043919657554268066052185938666111007509897582999153812509414956535116937843978899054864476555113077064570224959844112658722397643507423147272551006208 rfl
  have hInt13 : (338876432064341867844673607769084765468074233776278361700125159604386324092093679900799181479293357741623703952750688874533988402078501803102030034273008715338491590430883 : Int) * 1099511627776 < ((1449054609887 : Int)+1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 241842837288973240839395480966049254205848345876362232746457142867423465570597039641534256159289727781437760186052907637587688635791773371449786819124492576852727448993791 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P00AtanPositive.lo) = N3.frac (1449054609887) 1099511627776 := root129_rdn_cert (1449054609887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1449054609889 : Int)-1) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) < (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15289349282493215771566337013501164462496693766678722180400360011788114465134933524615565861629662299473597670557378150528934152190662349121034209082848891136250147241983 rfl
  have hInt17 : (338876432064575728206015644597049606297791838876972293226421379562887036531656321039595544975556932723282706640417151606926208212093984295326705728179265590743913752604509 : Int) * 1099511627776 ≤ (1449054609889 : Int) * ((613689422607421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 241842835309934432342873063610102357809403838048349621573566680438634504917971521073453807235504044381019026992050642564123324708560955134987475007685151108863749852758016 rfl
  have hBridge18 : (rup q11EdgeS003G038082P00AtanPositive.hi) = N3.frac (1449054609889) 1099511627776 := root129_rup_cert (1449054609889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P00AtanValue.lo = N3.frac (1449054609887) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082P00AtanValue.hi = N3.frac (1449054609889) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1449054609887 : Int) * 1099511627776 = (1449054609887 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P00AtanPositive.lo) = q11EdgeS003G038082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1449054609889 : Int) * 1099511627776 = (1449054609889 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P00AtanPositive.hi) = q11EdgeS003G038082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P00 : EV := ⟨⟨((164486384007 : Rat) / 1099511627776), ((164486384011 : Rat) / 1099511627776)⟩, ⟨((1613241600303 : Rat) / 2199023255552), ((1613241600305 : Rat) / 2199023255552)⟩, ⟨((1449054609887 : Rat) / 1099511627776), ((1449054609889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082P00AtU_exact : edge q11EdgeS003G038082P00U q11EdgeS003G038082Y = q11EdgeS003G038082P00 := by
  refine q11Edge082_exact q11EdgeS003G038082P00U q11EdgeS003G038082Y q11EdgeS003G038082P00LogArgument q11EdgeS003G038082P00AtanArgument q11EdgeS003G038082P00LogValue q11EdgeS003G038082P00AtanValue q11EdgeS003G038082P00
    q11EdgeS003G038082P00LogArgument_exact q11EdgeS003G038082P00AtanArgument_exact q11EdgeS003G038082P00LogValue_exact q11EdgeS003G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P00U = N3.frac (10666042290216522299031) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (10666042290216522299031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10666042290216522299031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P00LogValue.lo = N3.frac (1613241600303) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P00LogValue.hi = N3.frac (1613241600305) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1613241600303 : Int) * (2199023255552 : Int) = (1613241600303 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) = N3.frac (1613241600303) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1613241600305 : Int) * (2199023255552 : Int) = (1613241600305 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) = N3.frac (1613241600305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P00AtanValue.lo = N3.frac (1449054609887) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082P00AtanValue.hi = N3.frac (1449054609889) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1613241600303 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-585781655249 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-585781655249) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (10666042290216522299031 : Int) * (-585781655249 : Int) * (11632281946111866904061086269440000 : Int) = (-6247971907718869270934698128763719 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (-6247971907718869270934698128763719) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1449054609887 : Int) * (9087720270399896018797723648 : Int) = (6240746413956831433828046875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.lo) = N3.frac (6240746413956831433828046875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-6247971907718869270934698128763719 : Int) * 9087720270399896018797723648 + (6240746413956831433828046875 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (1740183502145874964365201871236281 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.lo)) = N3.frac (1740183502145874964365201871236281) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1613241600305 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-585781655247 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-585781655247) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (10666042290216522299031 : Int) * (-585781655247 : Int) * (11632281946111866904061086269440000 : Int) = (-6247971907697537186354265084165657 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (-6247971907697537186354265084165657) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1449054609889 : Int) * (9087720270399896018797723648 : Int) = (6240746413965444975886953125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.hi) = N3.frac (6240746413965444975886953125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-6247971907697537186354265084165657 : Int) * 9087720270399896018797723648 + (6240746413965444975886953125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (1740183502178232382781034915834343 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.hi)) = N3.frac (1740183502178232382781034915834343) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (164486384007 : Int) * 11632281946111866904061086269440000 ≤ (1740183502145874964365201871236281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7501550911883040073181566972461056 rfl
  have hInt80 : (1740183502145874964365201871236281 : Int) * 1099511627776 < ((164486384007 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4130731034228826830879519296978943 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.lo))) = N3.frac (164486384007) 1099511627776 := root129_rdn_cert (164486384007 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((164486384011 : Int)-1) * 11632281946111866904061086269440000 < (1740183502178232382781034915834343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8182062866569149478063461439111167 rfl
  have hInt84 : (1740183502178232382781034915834343 : Int) * 1099511627776 ≤ (164486384011 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3450219079542717425997624830328832 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.hi))) = N3.frac (164486384011) 1099511627776 := root129_rup_cert (164486384011 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P00.g.lo = N3.frac (164486384007) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (164486384007 : Int) * 1099511627776 = (164486384007 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.lo))) = q11EdgeS003G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P00.g.hi = N3.frac (164486384011) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (164486384011 : Int) * 1099511627776 = (164486384011 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P00AtanValue.hi))) = q11EdgeS003G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P00.l.lo = N3.frac (1613241600303) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1613241600303 : Int) * 2199023255552 = (1613241600303 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.lo) = q11EdgeS003G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P00.l.hi = N3.frac (1613241600305) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1613241600305 : Int) * 2199023255552 = (1613241600305 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P00LogValue.hi) = q11EdgeS003G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P00.a.lo = N3.frac (1449054609887) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1449054609887 : Int) * 1099511627776 = (1449054609887 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082P00AtanValue.lo = q11EdgeS003G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P00.a.hi = N3.frac (1449054609889) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1449054609889 : Int) * 1099511627776 = (1449054609889 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082P00AtanValue.hi = q11EdgeS003G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P00_exact : edge (q11EdgeS003G038082X - pinnedEdge 0) q11EdgeS003G038082Y = q11EdgeS003G038082P00 := by
  rw [q11EdgeS003G038082P00U_exact]
  exact q11EdgeS003G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
