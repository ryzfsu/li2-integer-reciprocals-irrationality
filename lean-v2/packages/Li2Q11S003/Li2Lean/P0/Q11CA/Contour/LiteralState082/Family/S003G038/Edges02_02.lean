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
def q11EdgeS003G038082P02U : Rat := ((9343604940276818587781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082P02LogArgument : Rat := ((94900327416341375291947879006821067202503961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082P02AtanArgument : Rat := ((9343604940276818587781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082P02U_exact : q11EdgeS003G038082X - pinnedEdge 2 = q11EdgeS003G038082P02U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (16 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (9343604940276818587781 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 2) = N3.frac (9343604940276818587781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P02U = N3.frac (9343604940276818587781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9343604940276818587781 : Int) * 5289749399758814845000 = (9343604940276818587781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 2) = q11EdgeS003G038082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P02LogArgument_exact : q11EdgeS003G038082P02U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P02LogArgument := by
  have hBridge1 : q11EdgeS003G038082P02U = N3.frac (9343604940276818587781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9343604940276818587781 : Int) * (9343604940276818587781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (87302953279965370648625379006821067202503961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082P02U * q11EdgeS003G038082P02U) = N3.frac (87302953279965370648625379006821067202503961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02U ^ 2) = (q11EdgeS003G038082P02U * q11EdgeS003G038082P02U) := pow_two q11EdgeS003G038082P02U
  have hBridge8 : (q11EdgeS003G038082P02U ^ 2) = N3.frac (87302953279965370648625379006821067202503961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((87302953279965370648625379006821067202503961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P02U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P02LogArgument = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 = (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P02U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P02AtanArgument_exact : q11EdgeS003G038082P02U / q11EdgeS003G038082Y = q11EdgeS003G038082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P02U = N3.frac (9343604940276818587781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9343604940276818587781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (9343604940276818587781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P02U / q11EdgeS003G038082Y) = N3.frac (9343604940276818587781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P02AtanArgument = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9343604940276818587781 : Int) * 2756333458850000000000 = (9343604940276818587781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P02U / q11EdgeS003G038082Y) = q11EdgeS003G038082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P02LogK : Int := 2
def q11EdgeS003G038082P02LogDown : Rat := ((466130321499 : Rat) / 549755813888)
def q11EdgeS003G038082P02LogUp : Rat := ((932260642999 : Rat) / 1099511627776)
def q11EdgeS003G038082P02LogY : Rat := ((-83625492389 : Rat) / 1015886135387)
theorem q11EdgeS003G038082P02LogK_exact : logRed q11EdgeS003G038082P02LogArgument = q11EdgeS003G038082P02LogK := by
  have hBridge1 : q11EdgeS003G038082P02LogArgument = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7265918372779054536544889269811652306001641 : Int) * 94900327416341375291947879006821067202503961 + (-24642685217913707604236874059237713143414935 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P02LogArgument.num = (94900327416341375291947879006821067202503961 : Int) ∧ q11EdgeS003G038082P02LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (7265918372779054536544889269811652306001641) (-24642685217913707604236874059237713143414935) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 94900327416341375291947879006821067202503961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (94900327416341375291947879006821067202503961 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 94900327416341375291947879006821067202503961 = 146 := N3.log2 hInt5 hInt6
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
  have hInt21 : (94900327416341375291947879006821067202503961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P02LogArgument / pow2z (2 : Int)) = N3.frac (94900327416341375291947879006821067202503961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (94900327416341375291947879006821067202503961 : Int) * 3 ≤ (4 : Int) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163002197146955745198682063443414782792488117 rfl
  have hBridge42 : (q11EdgeS003G038082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (111925794848994967768631425115969496100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111925794848994967768631425115969496099999999 rfl
  have hInt45 : (2 : Int) * 111925794848994967768631425115969496100000000 ≤ (94900327416341375291947879006821067202503961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60849392551034190338580786788524209407511883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 94900327416341375291947879006821067202503961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G038082P02LogDown_exact : rdn (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK) = q11EdgeS003G038082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogArgument = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94900327416341375291947879006821067202503961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK) = N3.frac (94900327416341375291947879006821067202503961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111925794848994967768631425115969496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (932260642998 : Int) * 111925794848994967768631425115969496100000000 ≤ (94900327416341375291947879006821067202503961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30581043697501999457720654654563474397620736 rfl
  have hInt18 : (94900327416341375291947879006821067202503961 : Int) * 1099511627776 < ((932260642998 : Int)+1) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81344751151492968310910770461406021702379263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK)) = N3.frac (932260642998) 1099511627776 := root129_rdn_cert (932260642998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P02LogDown = N3.frac (466130321499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (932260642998 : Int) * 549755813888 = (466130321499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK)) = q11EdgeS003G038082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P02LogUp_exact : rup (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK) = q11EdgeS003G038082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogArgument = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (111925794848994967768631425115969496100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94900327416341375291947879006821067202503961 : Int) * 1 * (111925794848994967768631425115969496100000000 : Int) = (94900327416341375291947879006821067202503961 : Int) * 27981448712248741942157856278992374025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK) = N3.frac (94900327416341375291947879006821067202503961) (111925794848994967768631425115969496100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (111925794848994967768631425115969496100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((932260642999 : Int)-1) * 111925794848994967768631425115969496100000000 < (94900327416341375291947879006821067202503961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30581043697501999457720654654563474397620735 rfl
  have hInt18 : (94900327416341375291947879006821067202503961 : Int) * 1099511627776 ≤ (932260642999 : Int) * 111925794848994967768631425115969496100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 81344751151492968310910770461406021702379264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK)) = N3.frac (932260642999) 1099511627776 := root129_rup_cert (932260642999 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P02LogUp = N3.frac (932260642999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (932260642999 : Int) * 1099511627776 = (932260642999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P02LogArgument / pow2z q11EdgeS003G038082P02LogK)) = q11EdgeS003G038082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P02LogY_exact : logCoordinate q11EdgeS003G038082P02LogDown = q11EdgeS003G038082P02LogY := by
  have hBridge1 : q11EdgeS003G038082P02LogDown = N3.frac (466130321499) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((466130321499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-83625492389 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P02LogDown - (1 : Rat)) = N3.frac (-83625492389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((466130321499 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1015886135387 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P02LogDown + (1 : Rat)) = N3.frac (1015886135387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-83625492389 : Int) * 549755813888 * (1015886135387 : Int) = (-83625492389 : Int) * 549755813888 * (1015886135387 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P02LogDown - (1 : Rat)) / (q11EdgeS003G038082P02LogDown + (1 : Rat))) = N3.frac (-83625492389) (1015886135387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P02LogDown = ((q11EdgeS003G038082P02LogDown - (1 : Rat)) / (q11EdgeS003G038082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P02LogDown = N3.frac (-83625492389) (1015886135387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt23 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-83625492389 : Int) * 1015886135387 = (-83625492389 : Int) * 1015886135387 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P02LogDown = q11EdgeS003G038082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P02LogH0 : Rat := ((4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132 : Rat) / 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785)
def q11EdgeS003G038082P02LogH1 : Rat := ((1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107 : Rat) / 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265)
def q11EdgeS003G038082P02LogH2 : Rat := ((765440613851404166021425637485626407210242022404585841626593786743059196512 : Rat) / 3808670816004293183427595171406580980510378442506941772654901161881684855185)
def q11EdgeS003G038082P02LogH3 : Rat := ((106001214678131608673566325340309094285276955517695 : Rat) / 738096876396342189673070292885843985110948492739173)
def q11EdgeS003G038082P02LogH4 : Rat := ((11415210047582599302383348 : Rat) / 102170439367081875270337131)
def q11EdgeS003G038082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P02LogP1 : Rat := ((6993222977302696927321 : Rat) / 1032024640071534093639769)
def q11EdgeS003G038082P02LogP2 : Rat := ((48905167610274396743508657939043574756237041 : Rat) / 1065074857714779494477734910369183239698338373361)
def q11EdgeS003G038082P02LogP3 : Rat := ((342004741841010536547267274621689951700242971775931770891025097161 : Rat) / 1099183496682335695072899039366978637953933172440675836264040739359793609)
def q11EdgeS003G038082P02LogP4 : Rat := ((2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681 : Rat) / 1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321)
def q11EdgeS003G038082P02LogP5 : Rat := ((16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601 : Rat) / 1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849)
def q11EdgeS003G038082P02LogP6 : Rat := ((116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921 : Rat) / 1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881)
theorem q11EdgeS003G038082P02LogH6_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 6 0 = q11EdgeS003G038082P02LogH6 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P02LogH5_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 5 1 = q11EdgeS003G038082P02LogH5 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1032024640071534093639769 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH6)) = q11EdgeS003G038082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 5 0 q11EdgeS003G038082P02LogH6 q11EdgeS003G038082P02LogH5 q11EdgeS003G038082P02LogH6_exact hBridge32
theorem q11EdgeS003G038082P02LogH4_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 4 2 = q11EdgeS003G038082P02LogH4 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH4 = N3.frac (11415210047582599302383348) (102170439367081875270337131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11352271040786875030037459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (1 : Int) * (11352271040786875030037459 : Int) = (6993222977302696927321 : Int) * 1032024640071534093639769 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH5) = N3.frac (6993222977302696927321) (11352271040786875030037459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11352271040786875030037459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102170439367081875270337131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11352271040786875030037459 + (6993222977302696927321 : Int) * 9) * (102170439367081875270337131 : Int) = (11415210047582599302383348 : Int) * 9 * 11352271040786875030037459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH5)) = N3.frac (11415210047582599302383348) (102170439367081875270337131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102170439367081875270337131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102170439367081875270337131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11415210047582599302383348 : Int) * 102170439367081875270337131 = (11415210047582599302383348 : Int) * 102170439367081875270337131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH5)) = q11EdgeS003G038082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 4 1 q11EdgeS003G038082P02LogH5 q11EdgeS003G038082P02LogH4 q11EdgeS003G038082P02LogH5_exact hBridge32
theorem q11EdgeS003G038082P02LogH3_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 3 3 = q11EdgeS003G038082P02LogH3 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH3 = N3.frac (106001214678131608673566325340309094285276955517695) (738096876396342189673070292885843985110948492739173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH4 = N3.frac (11415210047582599302383348) (102170439367081875270337131) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102170439367081875270337131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (105442410913763169953295756126549140730135498962739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (11415210047582599302383348 : Int) * (105442410913763169953295756126549140730135498962739 : Int) = (79829109195491245752938459108564793591636650708 : Int) * 1032024640071534093639769 * 102170439367081875270337131 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH4) = N3.frac (79829109195491245752938459108564793591636650708) (105442410913763169953295756126549140730135498962739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105442410913763169953295756126549140730135498962739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (738096876396342189673070292885843985110948492739173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 105442410913763169953295756126549140730135498962739 + (79829109195491245752938459108564793591636650708 : Int) * 7) * (738096876396342189673070292885843985110948492739173 : Int) = (106001214678131608673566325340309094285276955517695 : Int) * 7 * 105442410913763169953295756126549140730135498962739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH4)) = N3.frac (106001214678131608673566325340309094285276955517695) (738096876396342189673070292885843985110948492739173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (738096876396342189673070292885843985110948492739173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (738096876396342189673070292885843985110948492739173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106001214678131608673566325340309094285276955517695 : Int) * 738096876396342189673070292885843985110948492739173 = (106001214678131608673566325340309094285276955517695 : Int) * 738096876396342189673070292885843985110948492739173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH4)) = q11EdgeS003G038082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 3 2 q11EdgeS003G038082P02LogH4 q11EdgeS003G038082P02LogH3 q11EdgeS003G038082P02LogH4_exact hBridge32
theorem q11EdgeS003G038082P02LogH2_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 2 4 = q11EdgeS003G038082P02LogH2 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH2 = N3.frac (765440613851404166021425637485626407210242022404585841626593786743059196512) (3808670816004293183427595171406580980510378442506941772654901161881684855185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH3 = N3.frac (106001214678131608673566325340309094285276955517695) (738096876396342189673070292885843985110948492739173) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (738096876396342189673070292885843985110948492739173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (761734163200858636685519034281316196102075688501388354530980232376336971037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (106001214678131608673566325340309094285276955517695 : Int) * (761734163200858636685519034281316196102075688501388354530980232376336971037 : Int) = (741290130109105867181320640862042221633266780639497419122710873344445095 : Int) * 1032024640071534093639769 * 738096876396342189673070292885843985110948492739173 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH3) = N3.frac (741290130109105867181320640862042221633266780639497419122710873344445095) (761734163200858636685519034281316196102075688501388354530980232376336971037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (761734163200858636685519034281316196102075688501388354530980232376336971037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3808670816004293183427595171406580980510378442506941772654901161881684855185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 761734163200858636685519034281316196102075688501388354530980232376336971037 + (741290130109105867181320640862042221633266780639497419122710873344445095 : Int) * 5) * (3808670816004293183427595171406580980510378442506941772654901161881684855185 : Int) = (765440613851404166021425637485626407210242022404585841626593786743059196512 : Int) * 5 * 761734163200858636685519034281316196102075688501388354530980232376336971037 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH3)) = N3.frac (765440613851404166021425637485626407210242022404585841626593786743059196512) (3808670816004293183427595171406580980510378442506941772654901161881684855185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3808670816004293183427595171406580980510378442506941772654901161881684855185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3808670816004293183427595171406580980510378442506941772654901161881684855185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (765440613851404166021425637485626407210242022404585841626593786743059196512 : Int) * 3808670816004293183427595171406580980510378442506941772654901161881684855185 = (765440613851404166021425637485626407210242022404585841626593786743059196512 : Int) * 3808670816004293183427595171406580980510378442506941772654901161881684855185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH3)) = q11EdgeS003G038082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 2 3 q11EdgeS003G038082P02LogH3 q11EdgeS003G038082P02LogH2 q11EdgeS003G038082P02LogH3_exact hBridge32
theorem q11EdgeS003G038082P02LogH1_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 1 5 = q11EdgeS003G038082P02LogH1 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH1 = N3.frac (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107) (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH2 = N3.frac (765440613851404166021425637485626407210242022404585841626593786743059196512) (3808670816004293183427595171406580980510378442506941772654901161881684855185) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3808670816004293183427595171406580980510378442506941772654901161881684855185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (765440613851404166021425637485626407210242022404585841626593786743059196512 : Int) * (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) = (5352896888546320599394076555097339192059415730576175477654599697856950244205430619131793520704352 : Int) * 1032024640071534093639769 * 3808670816004293183427595171406580980510378442506941772654901161881684855185 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH2) = N3.frac (5352896888546320599394076555097339192059415730576175477654599697856950244205430619131793520704352) (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 + (5352896888546320599394076555097339192059415730576175477654599697856950244205430619131793520704352 : Int) * 3) * (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) = (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107 : Int) * 3 * 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH2)) = N3.frac (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107) (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107 : Int) * 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 = (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107 : Int) * 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH2)) = q11EdgeS003G038082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 1 4 q11EdgeS003G038082P02LogH2 q11EdgeS003G038082P02LogH1 q11EdgeS003G038082P02LogH2_exact hBridge32
theorem q11EdgeS003G038082P02LogH0_exact : hsum (q11EdgeS003G038082P02LogY ^ 2) 0 6 = q11EdgeS003G038082P02LogH0 := by
  have hBridge1 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt2 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge6 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge8 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P02LogH0 = N3.frac (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132) (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P02LogH1 = N3.frac (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107) (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265) := rfl
  have hInt19 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6993222977302696927321 : Int) * (1315566939567808562558202206256244448348095671823731104383243682205000857855958003706924780294655107 : Int) * (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) = (9200052949965387359511628916215183440976160623676001107125267733812639800865636033563485119302162183368058648888340478347 : Int) * 1032024640071534093639769 * 3930642128037786725876424389103441327468108768279464786716767247521431722835257719263378960321852265 := rfl
  have hBridge23 : ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH1) = N3.frac (9200052949965387359511628916215183440976160623676001107125267733812639800865636033563485119302162183368058648888340478347) (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 + (9200052949965387359511628916215183440976160623676001107125267733812639800865636033563485119302162183368058648888340478347 : Int) * 1) * (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) = (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132 : Int) * 1 * 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH1)) = N3.frac (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132) (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132 : Int) * 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 = (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132 : Int) * 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P02LogY ^ 2) * q11EdgeS003G038082P02LogH1)) = q11EdgeS003G038082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 0 5 q11EdgeS003G038082P02LogH1 q11EdgeS003G038082P02LogH0 q11EdgeS003G038082P02LogH1_exact hBridge32
theorem q11EdgeS003G038082P02LogP0_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P02LogP0 := by
  have hBridge1 : q11EdgeS003G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P02LogP1_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P02LogP1 := by
  have hBridge1 : q11EdgeS003G038082P02LogP1 = N3.frac (6993222977302696927321) (1032024640071534093639769) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6993222977302696927321 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP0 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6993222977302696927321 : Int) * 1032024640071534093639769 = (6993222977302696927321 : Int) * 1032024640071534093639769 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP0 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 0 q11EdgeS003G038082P02LogP0 q11EdgeS003G038082P02LogP1 q11EdgeS003G038082P02LogP0_exact hBridge19
theorem q11EdgeS003G038082P02LogP2_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P02LogP2 := by
  have hBridge1 : q11EdgeS003G038082P02LogP2 = N3.frac (48905167610274396743508657939043574756237041) (1065074857714779494477734910369183239698338373361) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP1 = N3.frac (6993222977302696927321) (1032024640071534093639769) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1065074857714779494477734910369183239698338373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6993222977302696927321 : Int) * (6993222977302696927321 : Int) * (1065074857714779494477734910369183239698338373361 : Int) = (48905167610274396743508657939043574756237041 : Int) * 1032024640071534093639769 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP1 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (48905167610274396743508657939043574756237041) (1065074857714779494477734910369183239698338373361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1065074857714779494477734910369183239698338373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1065074857714779494477734910369183239698338373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48905167610274396743508657939043574756237041 : Int) * 1065074857714779494477734910369183239698338373361 = (48905167610274396743508657939043574756237041 : Int) * 1065074857714779494477734910369183239698338373361 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP1 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 1 q11EdgeS003G038082P02LogP1 q11EdgeS003G038082P02LogP2 q11EdgeS003G038082P02LogP1_exact hBridge19
theorem q11EdgeS003G038082P02LogP3_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P02LogP3 := by
  have hBridge1 : q11EdgeS003G038082P02LogP3 = N3.frac (342004741841010536547267274621689951700242971775931770891025097161) (1099183496682335695072899039366978637953933172440675836264040739359793609) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP2 = N3.frac (48905167610274396743508657939043574756237041) (1065074857714779494477734910369183239698338373361) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1065074857714779494477734910369183239698338373361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1099183496682335695072899039366978637953933172440675836264040739359793609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48905167610274396743508657939043574756237041 : Int) * (6993222977302696927321 : Int) * (1099183496682335695072899039366978637953933172440675836264040739359793609 : Int) = (342004741841010536547267274621689951700242971775931770891025097161 : Int) * 1065074857714779494477734910369183239698338373361 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP2 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (342004741841010536547267274621689951700242971775931770891025097161) (1099183496682335695072899039366978637953933172440675836264040739359793609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1099183496682335695072899039366978637953933172440675836264040739359793609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1099183496682335695072899039366978637953933172440675836264040739359793609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342004741841010536547267274621689951700242971775931770891025097161 : Int) * 1099183496682335695072899039366978637953933172440675836264040739359793609 = (342004741841010536547267274621689951700242971775931770891025097161 : Int) * 1099183496682335695072899039366978637953933172440675836264040739359793609 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP2 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 2 q11EdgeS003G038082P02LogP2 q11EdgeS003G038082P02LogP3 q11EdgeS003G038082P02LogP2_exact hBridge19
theorem q11EdgeS003G038082P02LogP4_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P02LogP4 := by
  have hBridge1 : q11EdgeS003G038082P02LogP4 = N3.frac (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681) (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP3 = N3.frac (342004741841010536547267274621689951700242971775931770891025097161) (1099183496682335695072899039366978637953933172440675836264040739359793609) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1099183496682335695072899039366978637953933172440675836264040739359793609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (342004741841010536547267274621689951700242971775931770891025097161 : Int) * (6993222977302696927321 : Int) * (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 : Int) = (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681 : Int) * 1099183496682335695072899039366978637953933172440675836264040739359793609 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP3 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681) (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681 : Int) * 1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 = (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681 : Int) * 1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP3 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 3 q11EdgeS003G038082P02LogP3 q11EdgeS003G038082P02LogP4 q11EdgeS003G038082P02LogP3_exact hBridge19
theorem q11EdgeS003G038082P02LogP5_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P02LogP5 := by
  have hBridge1 : q11EdgeS003G038082P02LogP5 = N3.frac (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601) (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP4 = N3.frac (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681) (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2391715418989031949565933485563014529307482797786213002985116746100418115543530180435681 : Int) * (6993222977302696927321 : Int) * (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 : Int) = (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601 : Int) * 1134384452536157785245721324416577583684879875405328942775401803036488231698487076266487434436321 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP4 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601) (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601 : Int) * 1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 = (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601 : Int) * 1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP4 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 4 q11EdgeS003G038082P02LogP4 q11EdgeS003G038082P02LogP5 q11EdgeS003G038082P02LogP4_exact hBridge19
theorem q11EdgeS003G038082P02LogP6_exact : (q11EdgeS003G038082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P02LogP6 := by
  have hBridge1 : q11EdgeS003G038082P02LogP6 = N3.frac (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921) (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881) := rfl
  have hBridge2 : q11EdgeS003G038082P02LogP5 = N3.frac (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601) (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849) := rfl
  have hBridge3 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hInt4 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge8 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge10 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge9.trans hBridge8
  have hInt11 : (1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16725799223243245249045829295026877293514916611254243651194639074917330154665114374004151975281446347772140601 : Int) * (6993222977302696927321 : Int) * (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 : Int) = (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921 : Int) * 1170712706331372488952632465058388278016226544472128360086929772930361837264123581115150400567122166163673588433743649849 * 1032024640071534093639769 := rfl
  have hBridge15 : (q11EdgeS003G038082P02LogP5 * (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921) (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921 : Int) * 1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 = (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921 : Int) * 1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 := rfl
  have hBridge19 : (q11EdgeS003G038082P02LogP5 * (q11EdgeS003G038082P02LogY ^ 2)) = q11EdgeS003G038082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02LogY ^ 2) 5 q11EdgeS003G038082P02LogP5 q11EdgeS003G038082P02LogP6 q11EdgeS003G038082P02LogP5_exact hBridge19
def q11EdgeS003G038082P02LogPositive : QI := ⟨((1342817510365 : Rat) / 1099511627776), ((41963047199 : Rat) / 34359738368)⟩
theorem q11EdgeS003G038082P02LogPositive_exact : logPos q11EdgeS003G038082P02LogArgument q11EdgeS003G038082P02LogK = q11EdgeS003G038082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P02LogArgument q11EdgeS003G038082P02LogK q11EdgeS003G038082P02LogDown q11EdgeS003G038082P02LogUp q11EdgeS003G038082P02LogY q11EdgeS003G038082P02LogH0 q11EdgeS003G038082P02LogP6 q11EdgeS003G038082P02LogPositive
    q11EdgeS003G038082P02LogDown_exact q11EdgeS003G038082P02LogUp_exact q11EdgeS003G038082P02LogY_exact q11EdgeS003G038082P02LogH0_exact q11EdgeS003G038082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02LogDown = N3.frac (466130321499) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082P02LogUp = N3.frac (932260642999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P02LogY = N3.frac (-83625492389) (1015886135387) := rfl
  have hBridge7 : q11EdgeS003G038082P02LogH0 = N3.frac (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132) (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785) := rfl
  have hBridge8 : q11EdgeS003G038082P02LogP6 = N3.frac (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921) (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (466130321499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 466130321498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1015886135387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015886135386 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-83625492389 : Int) * 1 < (0 : Int) * 1015886135387 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83625492388 rfl
  have hBridge16 : q11EdgeS003G038082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082P02LogY) = N3.frac (83625492389) (1015886135387) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-83625492389) (1015886135387))
  have hInt18 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-83625492389 : Int) * (4065719580388171061580383120343530566767201137219600768808336930937516405921053844597559623084380467940497042571810087205132 : Int) * (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) = (-339997801825559272775820378941991986476579435035389868713600128617862896837913722816252411028216567526538293938465913433526192347740348 : Int) * 1015886135387 * 4056519527438205674220871491427315383326224976595924767701211663203703766120188208563996137965078305757128983922921746726785 := rfl
  have hBridge22 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0) = N3.frac (-339997801825559272775820378941991986476579435035389868713600128617862896837913722816252411028216567526538293938465913433526192347740348) (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-339997801825559272775820378941991986476579435035389868713600128617862896837913722816252411028216567526538293938465913433526192347740348 : Int) * (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) = (-679995603651118545551640757883983972953158870070779737427200257235725793675827445632504822056433135053076587876931826867052384695480696 : Int) * 1 * 4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) = N3.frac (-679995603651118545551640757883983972953158870070779737427200257235725793675827445632504822056433135053076587876931826867052384695480696) (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1227398057407061605854701043671805292593854439083058170170772636375399338856553488648031464753839352459267539416326744954797861551638434795281893778518703947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83625492389 : Int) * (116967243441736263167537079613056274056283011280918823388396924879072386951984119340528834901700233843246872965039133710769490259921 : Int) * (1227398057407061605854701043671805292593854439083058170170772636375399338856553488648031464753839352459267539416326744954797861551638434795281893778518703947 : Int) = (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 1015886135387 * 1208204359378806285977220282663490670834958830764954876232005173762523431437970083804261234770755341200699842577983314908730709945125543077244881 := rfl
  have hBridge32 : ((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) = N3.frac (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269) (1227398057407061605854701043671805292593854439083058170170772636375399338856553488648031464753839352459267539416326744954797861551638434795281893778518703947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1015886135387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-83625492389 : Int) * (-83625492389 : Int) * (1032024640071534093639769 : Int) = (6993222977302696927321 : Int) * 1015886135387 * 1015886135387 := rfl
  have hBridge37 : (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) = N3.frac (6993222977302696927321) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082P02LogY ^ 2) = (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogY) := pow_two q11EdgeS003G038082P02LogY
  have hBridge39 : (q11EdgeS003G038082P02LogY ^ 2) = N3.frac (6993222977302696927321) (1032024640071534093639769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1032024640071534093639769 - (6993222977302696927321 : Int) * 1) * (1032024640071534093639769 : Int) = (1025031417094231396712448 : Int) * 1 * 1032024640071534093639769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2)) = N3.frac (1025031417094231396712448) (1032024640071534093639769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1227398057407061605854701043671805292593854439083058170170772636375399338856553488648031464753839352459267539416326744954797861551638434795281893778518703947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1032024640071534093639769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1219080941745209965806526602378024436408650194477071510719121493168139592367898177705699813914049163328570419741956397026696449312887675059735873585596596224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1025031417094231396712448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 1032024640071534093639769 * (1219080941745209965806526602378024436408650194477071510719121493168139592367898177705699813914049163328570419741956397026696449312887675059735873585596596224 : Int) = (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 1227398057407061605854701043671805292593854439083058170170772636375399338856553488648031464753839352459267539416326744954797861551638434795281893778518703947 * (1025031417094231396712448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))) = N3.frac (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269) (1219080941745209965806526602378024436408650194477071510719121493168139592367898177705699813914049163328570419741956397026696449312887675059735873585596596224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1219080941745209965806526602378024436408650194477071510719121493168139592367898177705699813914049163328570419741956397026696449312887675059735873585596596224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * (609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 : Int) = (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 1 * 1219080941745209965806526602378024436408650194477071510719121493168139592367898177705699813914049163328570419741956397026696449312887675059735873585596596224 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2)))) = N3.frac (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269) (609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G038082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((932260642999 : Int) * 549755813888 - (466130321499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (932260642998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (466130321499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (932260642998 : Int) = (1 : Int) * 1099511627776 * (466130321499 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) / q11EdgeS003G038082P02LogDown) = N3.frac (1) (932260642998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-679995603651118545551640757883983972953158870070779737427200257235725793675827445632504822056433135053076587876931826867052384695480696 : Int) * 609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 - (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795) * (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) = (-116169476204736856212399506450681203418002144364593889872213271720255807221078165136655773845510058558075822388922033958772559352395574112270024461475488149663 : Int) * 4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 * 609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) = N3.frac (-116169476204736856212399506450681203418002144364593889872213271720255807221078165136655773845510058558075822388922033958772559352395574112270024461475488149663) (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-116169476204736856212399506450681203418002144364593889872213271720255807221078165136655773845510058558075822388922033958772559352395574112270024461475488149663 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) * (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Int) = (81997721831827347235379222034696493943926993407018579724188229967003548774276071408362670067390534232094439798758531853679090153304046988710546102129278136846261122646722449 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogK : Rat) * L2.lo)) = N3.frac (81997721831827347235379222034696493943926993407018579724188229967003548774276071408362670067390534232094439798758531853679090153304046988710546102129278136846261122646722449) (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-679995603651118545551640757883983972953158870070779737427200257235725793675827445632504822056433135053076587876931826867052384695480696 : Int) * 609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 + (9781443326199226040462173083056924511122393117502478206193222232385872640433210880360261782307170468417961594185929939217107335064433217241269 : Int) * 4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795) * (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) = (-116169476204714261078315986238527735798180282868973197144111840995599500877721353770856373128376426353358692825139988467489989854235982594326025620743660818273 : Int) * 4120961945851098270837895871681258325375693188961748534953379636449301250308615302159164773466536670400443316501943027967893230609240795 * 609540470872604982903263301189012218204325097238535755359560746584069796183949088852849906957024581664285209870978198513348224656443837529867936792798298112 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) = N3.frac (-116169476204714261078315986238527735798180282868973197144111840995599500877721353770856373128376426353358692825139988467489989854235982594326025620743660818273) (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932260642998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-116169476204714261078315986238527735798180282868973197144111840995599500877721353770856373128376426353358692825139988467489989854235982594326025620743660818273 : Int) * 932260642998 + (1 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) * (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) = (-116169476203959086815468370666946683497963774408445567099955226247755205264997210051085603522837492128773561153683790696043477964078017164417269338293995097953 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 * 932260642998 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) / q11EdgeS003G038082P02LogDown)) = N3.frac (-116169476203959086815468370666946683497963774408445567099955226247755205264997210051085603522837492128773561153683790696043477964078017164417269338293995097953) (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-116169476203959086815468370666946683497963774408445567099955226247755205264997210051085603522837492128773561153683790696043477964078017164417269338293995097953 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360) * (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Int) = (81997721831901521105307503272437033249665910584399612762929345198243022074347934621918899806756826119811910398916171361580623301413436921955116788673494132291893574084802671 : Int) * 704019243857858755253269112873309112025995487310508797440292662304600614592461197625041642535363391822249417400979819282917199478192632346997466995682034319360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) / q11EdgeS003G038082P02LogDown)) + ((q11EdgeS003G038082P02LogK : Rat) * L2.hi)) = N3.frac (81997721831901521105307503272437033249665910584399612762929345198243022074347934621918899806756826119811910398916171361580623301413436921955116788673494132291893574084802671) (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1342817510365 : Int) * 67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 ≤ (81997721831827347235379222034696493943926993407018579724188229967003548774276071408362670067390534232094439798758531853679090153304046988710546102129278136846261122646722449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55426224304191002745773066869469823446385667186521340188975505041737236982690195081642051868412193057626563793963265160800923983269324282479706158352410020842977291271143424 rfl
  have hInt115 : (81997721831827347235379222034696493943926993407018579724188229967003548774276071408362670067390534232094439798758531853679090153304046988710546102129278136846261122646722449 : Int) * 1099511627776 < ((1342817510365 : Int)+1) * 67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11714282808107844000029727861032220470888377547528342184099280410590549900898710026336925576748042521124944670943410109557848244799278503298097929828325979157022708728856575 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogK : Rat) * L2.lo))) = N3.frac (1342817510365) 1099511627776 := root129_rdn_cert (1342817510365 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1342817510368 : Int)-1) * 67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 < (81997721831901521105307503272437033249665910584399612762929345198243022074347934621918899806756826119811910398916171361580623301413436921955116788673494132291893574084802671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2700242542883109340187893805571499785704542733101253200525868363986482929936855301735917147471642672873404398772240223860401939178011387448887332154477211335834254962589695 rfl
  have hInt119 : (81997721831901521105307503272437033249665910584399612762929345198243022074347934621918899806756826119811910398916171361580623301413436921955116788673494132291893574084802671 : Int) * 1099511627776 ≤ (1342817510368 : Int) * 67140507112298846745802794730502043917274044734049682373074785452327786883588905107978977445160235578751508464906675270358772228068602785777804088180736000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64440264569415737405614900924930544131569502000948429172548917088341303953652049806243060297688592905878104066134435046498370288890591398328916756026258788664165745037410304 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) / q11EdgeS003G038082P02LogDown)) + ((q11EdgeS003G038082P02LogK : Rat) * L2.hi))) = N3.frac (1342817510368) 1099511627776 := root129_rup_cert (1342817510368 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082P02LogPositive.lo = N3.frac (1342817510365) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G038082P02LogPositive.hi = N3.frac (41963047199) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1342817510365 : Int) * 1099511627776 = (1342817510365 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogK : Rat) * L2.lo))) = q11EdgeS003G038082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1342817510368 : Int) * 34359738368 = (41963047199 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082P02LogY * q11EdgeS003G038082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P02LogY) * q11EdgeS003G038082P02LogP6) / ((1 : Rat) - (q11EdgeS003G038082P02LogY ^ 2))))) + ((q11EdgeS003G038082P02LogUp - q11EdgeS003G038082P02LogDown) / q11EdgeS003G038082P02LogDown)) + ((q11EdgeS003G038082P02LogK : Rat) * L2.hi))) = q11EdgeS003G038082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082P02LogValue : QI := ⟨((1342817510365 : Rat) / 1099511627776), ((41963047199 : Rat) / 34359738368)⟩
theorem q11EdgeS003G038082P02LogValue_exact : logI q11EdgeS003G038082P02LogArgument = q11EdgeS003G038082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P02LogArgument q11EdgeS003G038082P02LogK q11EdgeS003G038082P02LogPositive q11EdgeS003G038082P02LogValue q11EdgeS003G038082P02LogK_exact q11EdgeS003G038082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02LogArgument = N3.frac (94900327416341375291947879006821067202503961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (94900327416341375291947879006821067202503961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94900327416341375291947879006821067202503960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P02LogPositive.lo = N3.frac (1342817510365) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P02LogPositive.hi = N3.frac (41963047199) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G038082P02LogValue.lo = N3.frac (1342817510365) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P02LogValue.hi = N3.frac (41963047199) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1342817510365 : Int) * 1099511627776 = (1342817510365 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P02LogPositive.lo = q11EdgeS003G038082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41963047199 : Int) * 34359738368 = (41963047199 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G038082P02LogPositive.hi = q11EdgeS003G038082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P02AtanMagnitude : Rat := ((9343604940276818587781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082P02AtanReduced : Rat := ((2756333458850000000000 : Rat) / 9343604940276818587781)
def q11EdgeS003G038082P02AtanRatio : Rat := ((1681728895123181412219 : Rat) / 40130753219957274351124)
def q11EdgeS003G038082P02AtanDown : Rat := ((46076395945 : Rat) / 1099511627776)
def q11EdgeS003G038082P02AtanUp : Rat := ((23038197973 : Rat) / 549755813888)
def q11EdgeS003G038082P02AtanIndex : Nat := 1
theorem q11EdgeS003G038082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P02AtanArgument = q11EdgeS003G038082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P02AtanArgument = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (9343604940276818587781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9343604940276818587781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P02AtanMagnitude = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9343604940276818587781 : Int) * 2756333458850000000000 = (9343604940276818587781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P02AtanArgument = q11EdgeS003G038082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P02AtanMagnitude = q11EdgeS003G038082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P02AtanMagnitude = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (9343604940276818587781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6587271481426818587780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (9343604940276818587781 : Int) = (2756333458850000000000 : Int) * 1 * (9343604940276818587781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P02AtanMagnitude) = N3.frac (2756333458850000000000) (9343604940276818587781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P02AtanReduced = N3.frac (2756333458850000000000) (9343604940276818587781) := rfl
  have hInt14 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 9343604940276818587781 = (2756333458850000000000 : Int) * 9343604940276818587781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P02AtanMagnitude) = q11EdgeS003G038082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P02AtanIndex_exact : atIdx q11EdgeS003G038082P02AtanReduced = q11EdgeS003G038082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P02AtanReduced = N3.frac (2756333458850000000000) (9343604940276818587781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (9343604940276818587781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9343604940276818587780 rfl
  have hInt12 : (1 : Int) * 9343604940276818587781 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12707062730523181412219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (9343604940276818587781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9343604940276818587780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 9343604940276818587781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5980147150030455763342 rfl
  have hBridge25 : q11EdgeS003G038082P02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P02AtanIndex]
theorem q11EdgeS003G038082P02AtanRatio_exact : (q11EdgeS003G038082P02AtanReduced - (q11EdgeS003G038082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P02AtanReduced * ((q11EdgeS003G038082P02AtanIndex : Rat) / 4)) = q11EdgeS003G038082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P02AtanReduced = N3.frac (2756333458850000000000) (9343604940276818587781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37374419761107274351124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 9343604940276818587781) * (37374419761107274351124 : Int) = (1681728895123181412219 : Int) * 9343604940276818587781 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P02AtanReduced - ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (1681728895123181412219) (37374419761107274351124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (9343604940276818587781 : Int) = (689083364712500000000 : Int) * 9343604940276818587781 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P02AtanReduced * ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (9343604940276818587781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 9343604940276818587781 + (689083364712500000000 : Int) * 1) * (9343604940276818587781 : Int) = (10032688304989318587781 : Int) * 1 * 9343604940276818587781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P02AtanReduced * ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (10032688304989318587781) (9343604940276818587781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (37374419761107274351124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9343604940276818587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40130753219957274351124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10032688304989318587781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1681728895123181412219 : Int) * 9343604940276818587781 * (40130753219957274351124 : Int) = (1681728895123181412219 : Int) * 37374419761107274351124 * (10032688304989318587781 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P02AtanReduced - ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P02AtanReduced * ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1681728895123181412219) (40130753219957274351124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P02AtanRatio = N3.frac (1681728895123181412219) (40130753219957274351124) := rfl
  have hInt35 : (40130753219957274351124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (40130753219957274351124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1681728895123181412219 : Int) * 40130753219957274351124 = (1681728895123181412219 : Int) * 40130753219957274351124 := rfl
  have hBridge38 : ((q11EdgeS003G038082P02AtanReduced - ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P02AtanReduced * ((q11EdgeS003G038082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P02AtanDown_exact : rdn q11EdgeS003G038082P02AtanRatio = q11EdgeS003G038082P02AtanDown := by
  have hBridge1 : q11EdgeS003G038082P02AtanRatio = N3.frac (1681728895123181412219) (40130753219957274351124) := rfl
  have hInt2 : 0 < (40130753219957274351124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46076395945 : Int) * 40130753219957274351124 ≤ (1681728895123181412219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20988133595276766402764 rfl
  have hInt4 : (1681728895123181412219 : Int) * 1099511627776 < ((46076395945 : Int)+1) * 40130753219957274351124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19142619624680507948359 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P02AtanRatio) = N3.frac (46076395945) 1099511627776 := root129_rdn_cert (46076395945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46076395945 : Int) * 1099511627776 = (46076395945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P02AtanRatio) = q11EdgeS003G038082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P02AtanUp_exact : rup q11EdgeS003G038082P02AtanRatio = q11EdgeS003G038082P02AtanUp := by
  have hBridge1 : q11EdgeS003G038082P02AtanRatio = N3.frac (1681728895123181412219) (40130753219957274351124) := rfl
  have hInt2 : 0 < (40130753219957274351124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46076395946 : Int)-1) * 40130753219957274351124 < (1681728895123181412219 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20988133595276766402763 rfl
  have hInt4 : (1681728895123181412219 : Int) * 1099511627776 ≤ (46076395946 : Int) * 40130753219957274351124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19142619624680507948360 rfl
  have hBridge5 : (rup q11EdgeS003G038082P02AtanRatio) = N3.frac (46076395946) 1099511627776 := root129_rup_cert (46076395946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P02AtanUp = N3.frac (23038197973) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46076395946 : Int) * 549755813888 = (23038197973 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P02AtanRatio) = q11EdgeS003G038082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P02AtanH0 : Rat := ((1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G038082P02AtanH1 : Rat := ((492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G038082P02AtanH2 : Rat := ((1222891215791258910014640792208725509183774835001318081580512146286154819893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082P02AtanH3 : Rat := ((144491318551917743442385697138360272551765101319199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082P02AtanH4 : Rat := ((13279076707391397209780711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P02AtanP1 : Rat := ((2123034263280412443025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P02AtanP2 : Rat := ((4507274483062603617705851869353248871150625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P02AtanP3 : Rat := ((9569098161551416503557105638697648072342956751544545199005640625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P02AtanP4 : Rat := ((20315523265667260666262065473977357149845210345543618066593652438505440863411437890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P02AtanP5 : Rat := ((43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P02AtanP6 : Rat := ((91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P02AtanH6_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 6 0 = q11EdgeS003G038082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P02AtanH5_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 5 1 = q11EdgeS003G038082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2123034263280412443025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH6)) = q11EdgeS003G038082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 5 0 q11EdgeS003G038082P02AtanH6 q11EdgeS003G038082P02AtanH5 q11EdgeS003G038082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_11845815b5c2b9b0 : q11EdgeS003G038082P02AtanH4 = N3.frac (13279076707391397209780711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanH4_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 4 2 = q11EdgeS003G038082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH4 = N3.frac (13279076707391397209780711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11845815b5c2b9b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2123034263280412443025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2123034263280412443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH5) = N3.frac (-2123034263280412443025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2123034263280412443025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279076707391397209780711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH5)) = N3.frac (13279076707391397209780711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279076707391397209780711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279076707391397209780711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH5)) = q11EdgeS003G038082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 4 1 q11EdgeS003G038082P02AtanH5 q11EdgeS003G038082P02AtanH4 q11EdgeS003G038082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aa211841b9d1a3a9 : q11EdgeS003G038082P02AtanH3 = N3.frac (144491318551917743442385697138360272551765101319199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanH3_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 3 3 = q11EdgeS003G038082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH3 = N3.frac (144491318551917743442385697138360272551765101319199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa211841b9d1a3a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH4 = N3.frac (13279076707391397209780711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_11845815b5c2b9b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2123034263280412443025 : Int) * (13279076707391397209780711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-28191934834520779968443042935963770596031490775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH4) = N3.frac (-28191934834520779968443042935963770596031490775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-28191934834520779968443042935963770596031490775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144491318551917743442385697138360272551765101319199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH4)) = N3.frac (144491318551917743442385697138360272551765101319199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144491318551917743442385697138360272551765101319199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144491318551917743442385697138360272551765101319199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH4)) = q11EdgeS003G038082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 3 2 q11EdgeS003G038082P02AtanH4 q11EdgeS003G038082P02AtanH3 q11EdgeS003G038082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f5d95057ba40ddda : q11EdgeS003G038082P02AtanH2 = N3.frac (1222891215791258910014640792208725509183774835001318081580512146286154819893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanH2_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 2 4 = q11EdgeS003G038082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH2 = N3.frac (1222891215791258910014640792208725509183774835001318081580512146286154819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5d95057ba40ddda
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH3 = N3.frac (144491318551917743442385697138360272551765101319199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aa211841b9d1a3a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2123034263280412443025 : Int) * (144491318551917743442385697138360272551765101319199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-306760020032286077316875161223404456934301106697171279552190241926136975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH3) = N3.frac (-306760020032286077316875161223404456934301106697171279552190241926136975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-306760020032286077316875161223404456934301106697171279552190241926136975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222891215791258910014640792208725509183774835001318081580512146286154819893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH3)) = N3.frac (1222891215791258910014640792208725509183774835001318081580512146286154819893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222891215791258910014640792208725509183774835001318081580512146286154819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222891215791258910014640792208725509183774835001318081580512146286154819893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH3)) = q11EdgeS003G038082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 2 3 q11EdgeS003G038082P02AtanH3 q11EdgeS003G038082P02AtanH2 q11EdgeS003G038082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_498a5ef94a43db9c : q11EdgeS003G038082P02AtanH1 = N3.frac (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanH1_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 1 5 = q11EdgeS003G038082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH1 = N3.frac (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_498a5ef94a43db9c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH2 = N3.frac (1222891215791258910014640792208725509183774835001318081580512146286154819893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5d95057ba40ddda
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2123034263280412443025 : Int) * (1222891215791258910014640792208725509183774835001318081580512146286154819893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-519247990277896647047791120578818353324069048827365862506218472400854509865243969527714999819265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH2) = N3.frac (-519247990277896647047791120578818353324069048827365862506218472400854509865243969527714999819265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-519247990277896647047791120578818353324069048827365862506218472400854509865243969527714999819265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH2)) = N3.frac (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH2)) = q11EdgeS003G038082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 1 4 q11EdgeS003G038082P02AtanH2 q11EdgeS003G038082P02AtanH1 q11EdgeS003G038082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e9ecd565e1512b53 : q11EdgeS003G038082P02AtanH0 = N3.frac (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanH0_exact : hsum (-q11EdgeS003G038082P02AtanDown ^ 2) 0 6 = q11EdgeS003G038082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge8 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (-2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P02AtanH0 = N3.frac (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9ecd565e1512b53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P02AtanH1 = N3.frac (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_498a5ef94a43db9c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2123034263280412443025 : Int) * (492893757307452332386202223004587720119900675615559423995260392934531902145462723085776527082529791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-1046430334920741469533526022448655829158005900870417567424189227591427116925174110665794096056909837599641287491652657775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH1) = N3.frac (-1046430334920741469533526022448655829158005900870417567424189227591427116925174110665794096056909837599641287491652657775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-1046430334920741469533526022448655829158005900870417567424189227591427116925174110665794096056909837599641287491652657775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH1)) = N3.frac (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P02AtanDown ^ 2)) * q11EdgeS003G038082P02AtanH1)) = q11EdgeS003G038082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P02AtanDown ^ 2) 0 5 q11EdgeS003G038082P02AtanH1 q11EdgeS003G038082P02AtanH0 q11EdgeS003G038082P02AtanH1_exact hBridge33
theorem q11EdgeS003G038082P02AtanP0_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_16823b1034e485da : q11EdgeS003G038082P02AtanP1 = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP1_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP1 = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16823b1034e485da
  have hBridge2 : q11EdgeS003G038082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP0 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2123034263280412443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2123034263280412443025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP0 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 0 q11EdgeS003G038082P02AtanP0 q11EdgeS003G038082P02AtanP1 q11EdgeS003G038082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5fc219bd21deedc1 : q11EdgeS003G038082P02AtanP2 = N3.frac (4507274483062603617705851869353248871150625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP2_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP2 = N3.frac (4507274483062603617705851869353248871150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fc219bd21deedc1
  have hBridge2 : q11EdgeS003G038082P02AtanP1 = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16823b1034e485da
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2123034263280412443025 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4507274483062603617705851869353248871150625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP1 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (4507274483062603617705851869353248871150625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4507274483062603617705851869353248871150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4507274483062603617705851869353248871150625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP1 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 1 q11EdgeS003G038082P02AtanP1 q11EdgeS003G038082P02AtanP2 q11EdgeS003G038082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d1b779cc47584494 : q11EdgeS003G038082P02AtanP3 = N3.frac (9569098161551416503557105638697648072342956751544545199005640625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP3_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP3 = N3.frac (9569098161551416503557105638697648072342956751544545199005640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1b779cc47584494
  have hBridge2 : q11EdgeS003G038082P02AtanP2 = N3.frac (4507274483062603617705851869353248871150625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5fc219bd21deedc1
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4507274483062603617705851869353248871150625 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (9569098161551416503557105638697648072342956751544545199005640625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP2 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (9569098161551416503557105638697648072342956751544545199005640625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9569098161551416503557105638697648072342956751544545199005640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (9569098161551416503557105638697648072342956751544545199005640625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP2 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 2 q11EdgeS003G038082P02AtanP2 q11EdgeS003G038082P02AtanP3 q11EdgeS003G038082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_487d62d0564aa9b2 : q11EdgeS003G038082P02AtanP4 = N3.frac (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP4_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP4 = N3.frac (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_487d62d0564aa9b2
  have hBridge2 : q11EdgeS003G038082P02AtanP3 = N3.frac (9569098161551416503557105638697648072342956751544545199005640625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d1b779cc47584494
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9569098161551416503557105638697648072342956751544545199005640625 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP3 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP3 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 3 q11EdgeS003G038082P02AtanP3 q11EdgeS003G038082P02AtanP4 q11EdgeS003G038082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2880d8474d7c23a8 : q11EdgeS003G038082P02AtanP5 = N3.frac (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP5_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP5 = N3.frac (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2880d8474d7c23a8
  have hBridge2 : q11EdgeS003G038082P02AtanP4 = N3.frac (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_487d62d0564aa9b2
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20315523265667260666262065473977357149845210345543618066593652438505440863411437890625 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP4 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP4 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 4 q11EdgeS003G038082P02AtanP4 q11EdgeS003G038082P02AtanP5 q11EdgeS003G038082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3924da7aee6c774d : q11EdgeS003G038082P02AtanP6 = N3.frac (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanP6_exact : (q11EdgeS003G038082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P02AtanP6 = N3.frac (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3924da7aee6c774d
  have hBridge2 : q11EdgeS003G038082P02AtanP5 = N3.frac (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2880d8474d7c23a8
  have hBridge3 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (46076395945 : Int) * (46076395945 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2123034263280412443025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P02AtanDown ^ 2) = (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanDown) := pow_two q11EdgeS003G038082P02AtanDown
  have hBridge10 : (q11EdgeS003G038082P02AtanDown ^ 2) = N3.frac (2123034263280412443025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (43130551969481971462083555808589299089749901991952216949953030189011604685181844960157188119013208994140625 : Int) * (2123034263280412443025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P02AtanP5 * (q11EdgeS003G038082P02AtanDown ^ 2)) = N3.frac (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P02AtanP5 * (q11EdgeS003G038082P02AtanDown ^ 2)) = q11EdgeS003G038082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P02AtanDown ^ 2) 5 q11EdgeS003G038082P02AtanP5 q11EdgeS003G038082P02AtanP6 q11EdgeS003G038082P02AtanP5_exact hBridge19
def q11EdgeS003G038082P02AtanSeries : QI := ⟨((1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755 : Rat) / (9009 * 2 ^ 520)), ((1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G038082P02AtanShifted : QI := ⟨((4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082P02AtanPositive : QI := ⟨((18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G038082P02AtanValue : QI := ⟨((1411702485273 : Rat) / 1099511627776), ((1411702485275 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b67229336694ee3a : q11EdgeS003G038082P02AtanSeries.lo = N3.frac (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0675c53815bb9787 : q11EdgeS003G038082P02AtanSeries.hi = N3.frac (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanSeries_exact : atser q11EdgeS003G038082P02AtanRatio = q11EdgeS003G038082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P02AtanRatio q11EdgeS003G038082P02AtanDown q11EdgeS003G038082P02AtanUp q11EdgeS003G038082P02AtanH0 q11EdgeS003G038082P02AtanP6 q11EdgeS003G038082P02AtanSeries
    q11EdgeS003G038082P02AtanDown_exact q11EdgeS003G038082P02AtanUp_exact q11EdgeS003G038082P02AtanH0_exact q11EdgeS003G038082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02AtanDown = N3.frac (46076395945) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P02AtanUp = N3.frac (23038197973) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P02AtanH0 = N3.frac (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e9ecd565e1512b53
  have hBridge7 : q11EdgeS003G038082P02AtanP6 = N3.frac (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3924da7aee6c774d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (46076395945 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46076395945 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (46076395945 : Int) * (1788452735179306911162018460175638573081328108529781476824222744855077374940745773767678435727078607347481256889622360251793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (82405456355039975809376102616451937136510092615076143150479728358817256771381023185704946047999107870281732590912499032487044164179385 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) = N3.frac (82405456355039975809376102616451937136510092615076143150479728358817256771381023185704946047999107870281732590912499032487044164179385) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (46076395945 : Int) * (91567639625406699221570759211883932703659208666435685597377274375946146205554706815814957404056025352607311501526250566650390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) = N3.frac (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat)) = N3.frac (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((82405456355039975809376102616451937136510092615076143150479728358817256771381023185704946047999107870281732590912499032487044164179385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) - ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat))) = N3.frac (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((82405456355039975809376102616451937136510092615076143150479728358817256771381023185704946047999107870281732590912499032487044164179385 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (4219106819129310554988617586281020232637536048860066081462289147690997416563998029603880165202594773109692722846275992920264010826416015625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1295087090241545320054205877210456657034171638471008062727765490563053215565788853553861125683405172172035131861820400655027979831911766738536721473506206791005 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) + ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat))) = N3.frac (1295087090241545320054205877210456657034171638471008062727765490563053215565788853553861125683405172172035131861820400655027979831911766738536721473506206791005) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23038197973 : Int) * 1099511627776 - (46076395945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082P02AtanUp - q11EdgeS003G038082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1295087090241545320054205877210456657034171638471008062727765490563053215565788853553861125683405172172035131861820400655027979831911766738536721473506206791005 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) + ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P02AtanUp - q11EdgeS003G038082P02AtanDown)) = N3.frac (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P02AtanSeries.lo = N3.frac (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b67229336694ee3a
  have hBridge52 : q11EdgeS003G038082P02AtanSeries.hi = N3.frac (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0675c53815bb9787
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) - ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat))) = q11EdgeS003G038082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanH0) + ((q11EdgeS003G038082P02AtanDown * q11EdgeS003G038082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P02AtanUp - q11EdgeS003G038082P02AtanDown)) = q11EdgeS003G038082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d703cf7af1a78fd7 : q11EdgeS003G038082P02AtanShifted.lo = N3.frac (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e354cd9ad80d5688 : q11EdgeS003G038082P02AtanShifted.hi = N3.frac (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanShifted_exact : atanS q11EdgeS003G038082P02AtanReduced = q11EdgeS003G038082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P02AtanReduced q11EdgeS003G038082P02AtanRatio q11EdgeS003G038082P02AtanIndex q11EdgeS003G038082P02AtanSeries q11EdgeS003G038082P02AtanShifted
    q11EdgeS003G038082P02AtanIndex_exact q11EdgeS003G038082P02AtanRatio_exact q11EdgeS003G038082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P02AtanSeries.lo = N3.frac (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b67229336694ee3a
  have hBridge9 : q11EdgeS003G038082P02AtanSeries.hi = N3.frac (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0675c53815bb9787
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1295087090241545314206523825897232227819947663885514020292140526843001626659056094854138706325703903141057222891024045124993865966973240551050802468093609134755 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P02AtanSeries.lo) = N3.frac (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1295087090269669152744002651222973466477378273719497183395034215661143360615053827548888394155069009854534131029999281477500732097576857551431429635830574986589 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P02AtanSeries.hi) = N3.frac (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P02AtanShifted.lo = N3.frac (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d703cf7af1a78fd7
  have hBridge21 : q11EdgeS003G038082P02AtanShifted.hi = N3.frac (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e354cd9ad80d5688
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P02AtanSeries.lo) = q11EdgeS003G038082P02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P02AtanSeries.hi) = q11EdgeS003G038082P02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_34f915501b717b97 : q11EdgeS003G038082P02AtanPositive.lo = N3.frac (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28a2af45f446793a : q11EdgeS003G038082P02AtanPositive.hi = N3.frac (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P02AtanPositive_exact : atanP q11EdgeS003G038082P02AtanMagnitude = q11EdgeS003G038082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P02AtanMagnitude q11EdgeS003G038082P02AtanReduced q11EdgeS003G038082P02AtanShifted q11EdgeS003G038082P02AtanPositive
    q11EdgeS003G038082P02AtanReduced_exact q11EdgeS003G038082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02AtanMagnitude = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (9343604940276818587781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6587271481426818587780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P02AtanShifted.lo = N3.frac (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d703cf7af1a78fd7
  have hBridge24 : q11EdgeS003G038082P02AtanShifted.hi = N3.frac (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e354cd9ad80d5688
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4229753094162243032812959997902961879203446869119414933146511855512548307696654706266564974093570419675661041558444065547534885665611981901890812036905107365909780388690348033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P02AtanShifted.hi) = N3.frac (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (4229753094148832541537495087659995274217397906462961116447830009162291973206244638708966742602198029840756824819888977295325542423000350484407930892559626878114198847211878399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P02AtanShifted.lo) = N3.frac (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P02AtanPositive.lo = N3.frac (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f915501b717b97
  have hBridge46 : q11EdgeS003G038082P02AtanPositive.hi = N3.frac (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a2af45f446793a
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P02AtanShifted.hi) = q11EdgeS003G038082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P02AtanShifted.lo) = q11EdgeS003G038082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P02AtanValue_exact : atanI q11EdgeS003G038082P02AtanArgument = q11EdgeS003G038082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P02AtanArgument q11EdgeS003G038082P02AtanMagnitude q11EdgeS003G038082P02AtanPositive q11EdgeS003G038082P02AtanValue
    q11EdgeS003G038082P02AtanMagnitude_exact q11EdgeS003G038082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02AtanArgument = N3.frac (9343604940276818587781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (9343604940276818587781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9343604940276818587781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P02AtanPositive.lo = N3.frac (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_34f915501b717b97
  have hBridge10 : q11EdgeS003G038082P02AtanPositive.hi = N3.frac (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28a2af45f446793a
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1411702485273 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4039856183829393666013379729875959467108494438205425869316366459412249188849616471053536134718879093076965947398890337441801177312832149114230660573827497672957197164899991552 rfl
  have hInt13 : (18931619884298253897160008629962436577725985944812511624741270471160068846488046946342040973606316931811015784439409028862694329794120113505212959941709836777575139343455664127 : Int) * 1099511627776 < ((1411702485273 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10705131809438777387461033259483960914051369658195559474911119508176785497055240061418153996163156182809203121253704002419217954798108603894487691952516694327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P02AtanPositive.lo) = N3.frac (1411702485273) 1099511627776 := root129_rdn_cert (1411702485273 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1411702485275 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4039859363184921235032226669415414618668424545054250596764281357438533252257809611218434898804090146665713245307600782375382478759402805527045469089005094813317128443444330495 rfl
  have hInt17 : (18931619884311664388509198480171744037979406972415765043345751637992330107699594443737584378527213604308278451832374293494334518379994716622000936746610021030414312647565854721 : Int) * 1099511627776 ≤ (1411702485275 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10705128630083249818442186319944505762491439551346734747463204610150501433647046921253255232077945129220455823344993557485636653351537947481672883437339097186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G038082P02AtanPositive.hi) = N3.frac (1411702485275) 1099511627776 := root129_rup_cert (1411702485275 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P02AtanValue.lo = N3.frac (1411702485273) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082P02AtanValue.hi = N3.frac (1411702485275) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1411702485273 : Int) * 1099511627776 = (1411702485273 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P02AtanPositive.lo) = q11EdgeS003G038082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1411702485275 : Int) * 1099511627776 = (1411702485275 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P02AtanPositive.hi) = q11EdgeS003G038082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P02 : EV := ⟨⟨((-20587236367 : Rat) / 1099511627776), ((-10293618181 : Rat) / 549755813888)⟩, ⟨((1342817510365 : Rat) / 2199023255552), ((41963047199 : Rat) / 68719476736)⟩, ⟨((1411702485273 : Rat) / 1099511627776), ((1411702485275 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082P02AtU_exact : edge q11EdgeS003G038082P02U q11EdgeS003G038082Y = q11EdgeS003G038082P02 := by
  refine q11Edge082_exact q11EdgeS003G038082P02U q11EdgeS003G038082Y q11EdgeS003G038082P02LogArgument q11EdgeS003G038082P02AtanArgument q11EdgeS003G038082P02LogValue q11EdgeS003G038082P02AtanValue q11EdgeS003G038082P02
    q11EdgeS003G038082P02LogArgument_exact q11EdgeS003G038082P02AtanArgument_exact q11EdgeS003G038082P02LogValue_exact q11EdgeS003G038082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P02U = N3.frac (9343604940276818587781) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (9343604940276818587781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9343604940276818587781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P02LogValue.lo = N3.frac (1342817510365) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P02LogValue.hi = N3.frac (41963047199) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1342817510365 : Int) * (2199023255552 : Int) = (1342817510365 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) = N3.frac (1342817510365) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (41963047199 : Int) * (68719476736 : Int) = (41963047199 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) = N3.frac (41963047199) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P02AtanValue.lo = N3.frac (1411702485273) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082P02AtanValue.hi = N3.frac (1411702485275) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1342817510365 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-856205745187 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) - (1 : Rat)) = N3.frac (-856205745187) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9343604940276818587781 : Int) * (-856205745187 : Int) * (11632281946111866904061086269440000 : Int) = (-8000048230622648089012644077760047 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) - (1 : Rat))) = N3.frac (-8000048230622648089012644077760047) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1411702485273 : Int) * (9087720270399896018797723648 : Int) = (6079879365780733244556328125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.lo) = N3.frac (6079879365780733244556328125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8000048230622648089012644077760047 : Int) * 9087720270399896018797723648 + (6079879365780733244556328125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-217802642423309535980544077760047 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.lo)) = N3.frac (-217802642423309535980544077760047) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((41963047199 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-26756429537 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) - (1 : Rat)) = N3.frac (-26756429537) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9343604940276818587781 : Int) * (-26756429537 : Int) * (363508810815995840751908945920000 : Int) = (-250001507206081789818494175687397 : Int) * 5289749399758814845000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) - (1 : Rat))) = N3.frac (-250001507206081789818494175687397) (363508810815995840751908945920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1411702485275 : Int) * (9087720270399896018797723648 : Int) = (6079879365789346786615234375 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.hi) = N3.frac (6079879365789346786615234375) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (363508810815995840751908945920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-250001507206081789818494175687397 : Int) * 9087720270399896018797723648 + (6079879365789346786615234375 : Int) * 363508810815995840751908945920000) * (363508810815995840751908945920000 : Int) = (-6806332574507918353884800687397 : Int) * 363508810815995840751908945920000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.hi)) = N3.frac (-6806332574507918353884800687397) (363508810815995840751908945920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-20587236367 : Int) * 11632281946111866904061086269440000 ≤ (-217802642423309535980544077760047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7424619426478836031673531816214528 rfl
  have hInt80 : (-217802642423309535980544077760047 : Int) * 1099511627776 < ((-20587236367 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4207662519633030872387554453225471 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.lo))) = N3.frac (-20587236367) 1099511627776 := root129_rdn_cert (-20587236367 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (363508810815995840751908945920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-20587236362 : Int)-1) * 363508810815995840751908945920000 < (-6806332574507918353884800687397 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119943163303273496124025290620927 rfl
  have hInt84 : (-6806332574507918353884800687397 : Int) * 1099511627776 ≤ (-20587236362 : Int) * 363508810815995840751908945920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243565647512722344627883655299072 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.hi))) = N3.frac (-20587236362) 1099511627776 := root129_rup_cert (-20587236362 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P02.g.lo = N3.frac (-20587236367) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-20587236367 : Int) * 1099511627776 = (-20587236367 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.lo))) = q11EdgeS003G038082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P02.g.hi = N3.frac (-10293618181) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-20587236362 : Int) * 549755813888 = (-10293618181 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P02AtanValue.hi))) = q11EdgeS003G038082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P02.l.lo = N3.frac (1342817510365) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1342817510365 : Int) * 2199023255552 = (1342817510365 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.lo) = q11EdgeS003G038082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P02.l.hi = N3.frac (41963047199) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (41963047199 : Int) * 68719476736 = (41963047199 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P02LogValue.hi) = q11EdgeS003G038082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P02.a.lo = N3.frac (1411702485273) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1411702485273 : Int) * 1099511627776 = (1411702485273 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082P02AtanValue.lo = q11EdgeS003G038082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P02.a.hi = N3.frac (1411702485275) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1411702485275 : Int) * 1099511627776 = (1411702485275 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082P02AtanValue.hi = q11EdgeS003G038082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P02_exact : edge (q11EdgeS003G038082X - pinnedEdge 2) q11EdgeS003G038082Y = q11EdgeS003G038082P02 := by
  rw [q11EdgeS003G038082P02U_exact]
  exact q11EdgeS003G038082P02AtU_exact

end Li2Lean.P0.Q11Data
end
