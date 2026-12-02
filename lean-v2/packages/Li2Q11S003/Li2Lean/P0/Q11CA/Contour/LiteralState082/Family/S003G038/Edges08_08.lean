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
def q11EdgeS003G038082P08U : Rat := ((5376292890457707454031 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082P08LogArgument : Rat := ((36501899380362095405145730392655539978148961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082P08AtanArgument : Rat := ((5376292890457707454031 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082P08U_exact : q11EdgeS003G038082X - pinnedEdge 8 = q11EdgeS003G038082P08U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (40 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (5376292890457707454031 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 8) = N3.frac (5376292890457707454031) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P08U = N3.frac (5376292890457707454031) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5376292890457707454031 : Int) * 5289749399758814845000 = (5376292890457707454031 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 8) = q11EdgeS003G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P08LogArgument_exact : q11EdgeS003G038082P08U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P08LogArgument := by
  have hBridge1 : q11EdgeS003G038082P08U = N3.frac (5376292890457707454031) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5376292890457707454031 : Int) * (5376292890457707454031 : Int) * (27981448712248741942157856278992374025000000 : Int) = (28904525243986090761823230392655539978148961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082P08U * q11EdgeS003G038082P08U) = N3.frac (28904525243986090761823230392655539978148961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08U ^ 2) = (q11EdgeS003G038082P08U * q11EdgeS003G038082P08U) := pow_two q11EdgeS003G038082P08U
  have hBridge8 : (q11EdgeS003G038082P08U ^ 2) = N3.frac (28904525243986090761823230392655539978148961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((28904525243986090761823230392655539978148961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P08U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P08LogArgument = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 = (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P08U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P08AtanArgument_exact : q11EdgeS003G038082P08U / q11EdgeS003G038082Y = q11EdgeS003G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P08U = N3.frac (5376292890457707454031) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5376292890457707454031 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (5376292890457707454031 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P08U / q11EdgeS003G038082Y) = N3.frac (5376292890457707454031) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P08AtanArgument = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5376292890457707454031 : Int) * 2756333458850000000000 = (5376292890457707454031 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P08U / q11EdgeS003G038082Y) = q11EdgeS003G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P08LogK : Int := 0
def q11EdgeS003G038082P08LogDown : Rat := ((1434316829601 : Rat) / 1099511627776)
def q11EdgeS003G038082P08LogUp : Rat := ((717158414801 : Rat) / 549755813888)
def q11EdgeS003G038082P08LogY : Rat := ((334805201825 : Rat) / 2533828457377)
theorem q11EdgeS003G038082P08LogK_exact : logRed q11EdgeS003G038082P08LogArgument = q11EdgeS003G038082P08LogK := by
  have hBridge1 : q11EdgeS003G038082P08LogArgument = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2710256489023292009704094961737811472756641 : Int) * 36501899380362095405145730392655539978148961 + (-3535539230818872618676921487185050352603808 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P08LogArgument.num = (36501899380362095405145730392655539978148961 : Int) ∧ q11EdgeS003G038082P08LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (2710256489023292009704094961737811472756641) (-3535539230818872618676921487185050352603808) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 36501899380362095405145730392655539978148961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (36501899380362095405145730392655539978148961 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 36501899380362095405145730392655539978148961 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36501899380362095405145730392655539978148961 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P08LogArgument / pow2z (0 : Int)) = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (36501899380362095405145730392655539978148961 : Int) * 3 ≤ (4 : Int) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2420096707908681553194233938002876165553117 rfl
  have hBridge42 : (q11EdgeS003G038082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt45 : (2 : Int) * 27981448712248741942157856278992374025000000 ≤ (36501899380362095405145730392655539978148961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53542800716588802331121478619981871884446883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 36501899380362095405145730392655539978148961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS003G038082P08LogDown_exact : rdn (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK) = q11EdgeS003G038082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogArgument = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36501899380362095405145730392655539978148961 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK) = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27981448712248741942157856278992374025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1434316829601 : Int) * 27981448712248741942157856278992374025000000 ≤ (36501899380362095405145730392655539978148961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22093609425340487766175546244424066488140736 rfl
  have hInt18 : (36501899380362095405145730392655539978148961 : Int) * 1099511627776 < ((1434316829601 : Int)+1) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5887839286908254175982310034568307536859263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK)) = N3.frac (1434316829601) 1099511627776 := root129_rdn_cert (1434316829601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P08LogDown = N3.frac (1434316829601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1434316829601 : Int) * 1099511627776 = (1434316829601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK)) = q11EdgeS003G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P08LogUp_exact : rup (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK) = q11EdgeS003G038082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS003G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogArgument = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36501899380362095405145730392655539978148961 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (36501899380362095405145730392655539978148961 : Int) * 27981448712248741942157856278992374025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK) = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27981448712248741942157856278992374025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1434316829602 : Int)-1) * 27981448712248741942157856278992374025000000 < (36501899380362095405145730392655539978148961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22093609425340487766175546244424066488140735 rfl
  have hInt18 : (36501899380362095405145730392655539978148961 : Int) * 1099511627776 ≤ (1434316829602 : Int) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5887839286908254175982310034568307536859264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK)) = N3.frac (1434316829602) 1099511627776 := root129_rup_cert (1434316829602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P08LogUp = N3.frac (717158414801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1434316829602 : Int) * 549755813888 = (717158414801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P08LogArgument / pow2z q11EdgeS003G038082P08LogK)) = q11EdgeS003G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P08LogY_exact : logCoordinate q11EdgeS003G038082P08LogDown = q11EdgeS003G038082P08LogY := by
  have hBridge1 : q11EdgeS003G038082P08LogDown = N3.frac (1434316829601) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1434316829601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (334805201825 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P08LogDown - (1 : Rat)) = N3.frac (334805201825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1434316829601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2533828457377 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P08LogDown + (1 : Rat)) = N3.frac (2533828457377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (334805201825 : Int) * 1099511627776 * (2533828457377 : Int) = (334805201825 : Int) * 1099511627776 * (2533828457377 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P08LogDown - (1 : Rat)) / (q11EdgeS003G038082P08LogDown + (1 : Rat))) = N3.frac (334805201825) (2533828457377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P08LogDown = ((q11EdgeS003G038082P08LogDown - (1 : Rat)) / (q11EdgeS003G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P08LogDown = N3.frac (334805201825) (2533828457377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt23 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (334805201825 : Int) * 2533828457377 = (334805201825 : Int) * 2533828457377 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P08LogDown = q11EdgeS003G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P08LogH0 : Rat := ((1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876 : Rat) / 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251)
def q11EdgeS003G038082P08LogH1 : Rat := ((56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073 : Rat) / 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219)
def q11EdgeS003G038082P08LogH2 : Rat := ((26531067551887550945726096681330280795420943144654216994789141955462196690336 : Rat) / 130999143231276308575288914824782523286183969309040992949396957388286544811055)
def q11EdgeS003G038082P08LogH3 : Rat := ((590999267881556450096187851141147478506841437442137 : Rat) / 4080787987945528454690451428689601211247832701887459)
def q11EdgeS003G038082P08LogH4 : Rat := ((71632003874070293412897044 : Rat) / 635608378489937243066292771)
def q11EdgeS003G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P08LogP1 : Rat := ((112094523169078983330625 : Rat) / 6420286651413507505720129)
def q11EdgeS003G038082P08LogP2 : Rat := ((12565182124503185000130423937867766618062890625 : Rat) / 41220080686318469239297489178682840517654875776641)
def q11EdgeS003G038082P08LogP3 : Rat := ((1408488098778819353545516049099841423568741491331500190012277587890625 : Rat) / 264644733800558199141997807726833380376129230927355541311913045228861706689)
def q11EdgeS003G038082P08LogP4 : Rat := ((157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625 : Rat) / 1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881)
def q11EdgeS003G038082P08LogP5 : Rat := ((17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625 : Rat) / 10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649)
def q11EdgeS003G038082P08LogP6 : Rat := ((1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625 : Rat) / 70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721)
theorem q11EdgeS003G038082P08LogH6_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 6 0 = q11EdgeS003G038082P08LogH6 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P08LogH5_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 5 1 = q11EdgeS003G038082P08LogH5 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6420286651413507505720129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH6)) = q11EdgeS003G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 5 0 q11EdgeS003G038082P08LogH6 q11EdgeS003G038082P08LogH5 q11EdgeS003G038082P08LogH6_exact hBridge32
theorem q11EdgeS003G038082P08LogH4_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 4 2 = q11EdgeS003G038082P08LogH4 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH4 = N3.frac (71632003874070293412897044) (635608378489937243066292771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70623153165548582562921419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (1 : Int) * (70623153165548582562921419 : Int) = (112094523169078983330625 : Int) * 6420286651413507505720129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH5) = N3.frac (112094523169078983330625) (70623153165548582562921419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70623153165548582562921419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635608378489937243066292771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70623153165548582562921419 + (112094523169078983330625 : Int) * 9) * (635608378489937243066292771 : Int) = (71632003874070293412897044 : Int) * 9 * 70623153165548582562921419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH5)) = N3.frac (71632003874070293412897044) (635608378489937243066292771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635608378489937243066292771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635608378489937243066292771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71632003874070293412897044 : Int) * 635608378489937243066292771 = (71632003874070293412897044 : Int) * 635608378489937243066292771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH5)) = q11EdgeS003G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 4 1 q11EdgeS003G038082P08LogH5 q11EdgeS003G038082P08LogH4 q11EdgeS003G038082P08LogH5_exact hBridge32
theorem q11EdgeS003G038082P08LogH3_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 3 3 = q11EdgeS003G038082P08LogH3 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH3 = N3.frac (590999267881556450096187851141147478506841437442137) (4080787987945528454690451428689601211247832701887459) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH4 = N3.frac (71632003874070293412897044) (635608378489937243066292771) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635608378489937243066292771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (71632003874070293412897044 : Int) * (4080787987945528454690451428689601211247832701887459 : Int) = (8029555317909527997551932756918734042865337172500 : Int) * 6420286651413507505720129 * 635608378489937243066292771 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH4) = N3.frac (8029555317909527997551932756918734042865337172500) (4080787987945528454690451428689601211247832701887459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4080787987945528454690451428689601211247832701887459 + (8029555317909527997551932756918734042865337172500 : Int) * 7) * (4080787987945528454690451428689601211247832701887459 : Int) = (590999267881556450096187851141147478506841437442137 : Int) * 7 * 4080787987945528454690451428689601211247832701887459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH4)) = N3.frac (590999267881556450096187851141147478506841437442137) (4080787987945528454690451428689601211247832701887459) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (590999267881556450096187851141147478506841437442137 : Int) * 4080787987945528454690451428689601211247832701887459 = (590999267881556450096187851141147478506841437442137 : Int) * 4080787987945528454690451428689601211247832701887459 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH4)) = q11EdgeS003G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 3 2 q11EdgeS003G038082P08LogH4 q11EdgeS003G038082P08LogH3 q11EdgeS003G038082P08LogH4_exact hBridge32
theorem q11EdgeS003G038082P08LogH2_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 2 4 = q11EdgeS003G038082P08LogH2 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH2 = N3.frac (26531067551887550945726096681330280795420943144654216994789141955462196690336) (130999143231276308575288914824782523286183969309040992949396957388286544811055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH3 = N3.frac (590999267881556450096187851141147478506841437442137) (4080787987945528454690451428689601211247832701887459) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4080787987945528454690451428689601211247832701887459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26199828646255261715057782964956504657236793861808198589879391477657308962211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (590999267881556450096187851141147478506841437442137 : Int) * (26199828646255261715057782964956504657236793861808198589879391477657308962211 : Int) = (66247781126457846133662743274755227636829856569203680981950095560977545625 : Int) * 6420286651413507505720129 * 4080787987945528454690451428689601211247832701887459 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH3) = N3.frac (66247781126457846133662743274755227636829856569203680981950095560977545625) (26199828646255261715057782964956504657236793861808198589879391477657308962211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26199828646255261715057782964956504657236793861808198589879391477657308962211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130999143231276308575288914824782523286183969309040992949396957388286544811055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26199828646255261715057782964956504657236793861808198589879391477657308962211 + (66247781126457846133662743274755227636829856569203680981950095560977545625 : Int) * 5) * (130999143231276308575288914824782523286183969309040992949396957388286544811055 : Int) = (26531067551887550945726096681330280795420943144654216994789141955462196690336 : Int) * 5 * 26199828646255261715057782964956504657236793861808198589879391477657308962211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH3)) = N3.frac (26531067551887550945726096681330280795420943144654216994789141955462196690336) (130999143231276308575288914824782523286183969309040992949396957388286544811055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130999143231276308575288914824782523286183969309040992949396957388286544811055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130999143231276308575288914824782523286183969309040992949396957388286544811055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26531067551887550945726096681330280795420943144654216994789141955462196690336 : Int) * 130999143231276308575288914824782523286183969309040992949396957388286544811055 = (26531067551887550945726096681330280795420943144654216994789141955462196690336 : Int) * 130999143231276308575288914824782523286183969309040992949396957388286544811055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH3)) = q11EdgeS003G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 2 3 q11EdgeS003G038082P08LogH3 q11EdgeS003G038082P08LogH2 q11EdgeS003G038082P08LogH3_exact hBridge32
theorem q11EdgeS003G038082P08LogH1_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 1 5 = q11EdgeS003G038082P08LogH1 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH1 = N3.frac (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073) (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH2 = N3.frac (26531067551887550945726096681330280795420943144654216994789141955462196690336) (130999143231276308575288914824782523286183969309040992949396957388286544811055) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130999143231276308575288914824782523286183969309040992949396957388286544811055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (26531067551887550945726096681330280795420943144654216994789141955462196690336 : Int) * (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) = (594797473279091740249729349950495797217692177053832533150877715283677419541946440020133117806068000 : Int) * 6420286651413507505720129 * 130999143231276308575288914824782523286183969309040992949396957388286544811055 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH2) = N3.frac (594797473279091740249729349950495797217692177053832533150877715283677419541946440020133117806068000) (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 + (594797473279091740249729349950495797217692177053832533150877715283677419541946440020133117806068000 : Int) * 3) * (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) = (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073 : Int) * 3 * 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH2)) = N3.frac (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073) (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073 : Int) * 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 = (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073 : Int) * 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH2)) = q11EdgeS003G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 1 4 q11EdgeS003G038082P08LogH2 q11EdgeS003G038082P08LogH1 q11EdgeS003G038082P08LogH2_exact hBridge32
theorem q11EdgeS003G038082P08LogH0_exact : hsum (q11EdgeS003G038082P08LogY ^ 2) 0 6 = q11EdgeS003G038082P08LogH0 := by
  have hBridge1 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt2 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge6 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge8 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P08LogH0 = N3.frac (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876) (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P08LogH1 = N3.frac (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073) (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219) := rfl
  have hInt19 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (112094523169078983330625 : Int) * (56664934182237052980751278327177218388801102523757814431573070688071013134822459814937763164207083073 : Int) * (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) = (6351828777565106988832464172629838589029444872145085210022768622735127286039661951501018945347484630702102732545321600010625 : Int) * 6420286651413507505720129 * 168210410126873883721504646931680167774750231040111945695266578918362007145841540124752890139203045219 := rfl
  have hBridge23 : ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH1) = N3.frac (6351828777565106988832464172629838589029444872145085210022768622735127286039661951501018945347484630702102732545321600010625) (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 + (6351828777565106988832464172629838589029444872145085210022768622735127286039661951501018945347484630702102732545321600010625 : Int) * 1) * (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) = (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876 : Int) * 1 * 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH1)) = N3.frac (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876) (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876 : Int) * 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 = (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876 : Int) * 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P08LogY ^ 2) * q11EdgeS003G038082P08LogH1)) = q11EdgeS003G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 0 5 q11EdgeS003G038082P08LogH1 q11EdgeS003G038082P08LogH0 q11EdgeS003G038082P08LogH1_exact hBridge32
theorem q11EdgeS003G038082P08LogP0_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P08LogP0 := by
  have hBridge1 : q11EdgeS003G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P08LogP1_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P08LogP1 := by
  have hBridge1 : q11EdgeS003G038082P08LogP1 = N3.frac (112094523169078983330625) (6420286651413507505720129) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (112094523169078983330625 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 1 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP0 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112094523169078983330625 : Int) * 6420286651413507505720129 = (112094523169078983330625 : Int) * 6420286651413507505720129 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP0 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 0 q11EdgeS003G038082P08LogP0 q11EdgeS003G038082P08LogP1 q11EdgeS003G038082P08LogP0_exact hBridge19
theorem q11EdgeS003G038082P08LogP2_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P08LogP2 := by
  have hBridge1 : q11EdgeS003G038082P08LogP2 = N3.frac (12565182124503185000130423937867766618062890625) (41220080686318469239297489178682840517654875776641) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP1 = N3.frac (112094523169078983330625) (6420286651413507505720129) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (41220080686318469239297489178682840517654875776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (112094523169078983330625 : Int) * (112094523169078983330625 : Int) * (41220080686318469239297489178682840517654875776641 : Int) = (12565182124503185000130423937867766618062890625 : Int) * 6420286651413507505720129 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP1 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (12565182124503185000130423937867766618062890625) (41220080686318469239297489178682840517654875776641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41220080686318469239297489178682840517654875776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (41220080686318469239297489178682840517654875776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12565182124503185000130423937867766618062890625 : Int) * 41220080686318469239297489178682840517654875776641 = (12565182124503185000130423937867766618062890625 : Int) * 41220080686318469239297489178682840517654875776641 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP1 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 1 q11EdgeS003G038082P08LogP1 q11EdgeS003G038082P08LogP2 q11EdgeS003G038082P08LogP1_exact hBridge19
theorem q11EdgeS003G038082P08LogP3_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P08LogP3 := by
  have hBridge1 : q11EdgeS003G038082P08LogP3 = N3.frac (1408488098778819353545516049099841423568741491331500190012277587890625) (264644733800558199141997807726833380376129230927355541311913045228861706689) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP2 = N3.frac (12565182124503185000130423937867766618062890625) (41220080686318469239297489178682840517654875776641) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (41220080686318469239297489178682840517654875776641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (264644733800558199141997807726833380376129230927355541311913045228861706689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12565182124503185000130423937867766618062890625 : Int) * (112094523169078983330625 : Int) * (264644733800558199141997807726833380376129230927355541311913045228861706689 : Int) = (1408488098778819353545516049099841423568741491331500190012277587890625 : Int) * 41220080686318469239297489178682840517654875776641 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP2 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (1408488098778819353545516049099841423568741491331500190012277587890625) (264644733800558199141997807726833380376129230927355541311913045228861706689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (264644733800558199141997807726833380376129230927355541311913045228861706689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (264644733800558199141997807726833380376129230927355541311913045228861706689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1408488098778819353545516049099841423568741491331500190012277587890625 : Int) * 264644733800558199141997807726833380376129230927355541311913045228861706689 = (1408488098778819353545516049099841423568741491331500190012277587890625 : Int) * 264644733800558199141997807726833380376129230927355541311913045228861706689 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP2 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 2 q11EdgeS003G038082P08LogP2 q11EdgeS003G038082P08LogP3 q11EdgeS003G038082P08LogP2_exact hBridge19
theorem q11EdgeS003G038082P08LogP4_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P08LogP4 := by
  have hBridge1 : q11EdgeS003G038082P08LogP4 = N3.frac (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625) (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP3 = N3.frac (1408488098778819353545516049099841423568741491331500190012277587890625) (264644733800558199141997807726833380376129230927355541311913045228861706689) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (264644733800558199141997807726833380376129230927355541311913045228861706689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1408488098778819353545516049099841423568741491331500190012277587890625 : Int) * (112094523169078983330625 : Int) * (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 : Int) = (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625 : Int) * 264644733800558199141997807726833380376129230927355541311913045228861706689 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP3 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625) (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625 : Int) * 1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 = (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625 : Int) * 1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP3 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 3 q11EdgeS003G038082P08LogP3 q11EdgeS003G038082P08LogP4 q11EdgeS003G038082P08LogP3_exact hBridge19
theorem q11EdgeS003G038082P08LogP5_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P08LogP5 := by
  have hBridge1 : q11EdgeS003G038082P08LogP5 = N3.frac (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625) (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP4 = N3.frac (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625) (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157883801821934373713660676209631750308544532273023261285484143921250087943924267730712890625 : Int) * (112094523169078983330625 : Int) * (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 : Int) = (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625 : Int) * 1699095051786604886075804514461415836108588192324363087830975544629919264099409496209625152921242881 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP4 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625) (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625 : Int) * 10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 = (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625 : Int) * 10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP4 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 4 q11EdgeS003G038082P08LogP4 q11EdgeS003G038082P08LogP5 q11EdgeS003G038082P08LogP4_exact hBridge19
theorem q11EdgeS003G038082P08LogP6_exact : (q11EdgeS003G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P08LogP6 := by
  have hBridge1 : q11EdgeS003G038082P08LogP6 = N3.frac (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625) (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721) := rfl
  have hBridge2 : q11EdgeS003G038082P08LogP5 = N3.frac (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625) (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649) := rfl
  have hBridge3 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hInt4 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge8 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge10 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge9.trans hBridge8
  have hInt11 : (10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17697909481351097255163075061200851706187294387890791414396699273177125651126033581581140467949161305332183837890625 : Int) * (112094523169078983330625 : Int) * (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 : Int) = (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625 : Int) * 10908677280468281607529555897692215702775532067987665131999901871008359211757748976725273489501682038278729287969343619651649 * 6420286651413507505720129 := rfl
  have hBridge15 : (q11EdgeS003G038082P08LogP5 * (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625) (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625 : Int) * 70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 = (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625 : Int) * 70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 := rfl
  have hBridge19 : (q11EdgeS003G038082P08LogP5 * (q11EdgeS003G038082P08LogY ^ 2)) = q11EdgeS003G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08LogY ^ 2) 5 q11EdgeS003G038082P08LogP5 q11EdgeS003G038082P08LogP6 q11EdgeS003G038082P08LogP5_exact hBridge19
def q11EdgeS003G038082P08LogPositive : QI := ⟨((292274987333 : Rat) / 1099511627776), ((292274987351 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P08LogPositive_exact : logPos q11EdgeS003G038082P08LogArgument q11EdgeS003G038082P08LogK = q11EdgeS003G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P08LogArgument q11EdgeS003G038082P08LogK q11EdgeS003G038082P08LogDown q11EdgeS003G038082P08LogUp q11EdgeS003G038082P08LogY q11EdgeS003G038082P08LogH0 q11EdgeS003G038082P08LogP6 q11EdgeS003G038082P08LogPositive
    q11EdgeS003G038082P08LogDown_exact q11EdgeS003G038082P08LogUp_exact q11EdgeS003G038082P08LogY_exact q11EdgeS003G038082P08LogH0_exact q11EdgeS003G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08LogDown = N3.frac (1434316829601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P08LogUp = N3.frac (717158414801) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P08LogY = N3.frac (334805201825) (2533828457377) := rfl
  have hBridge7 : q11EdgeS003G038082P08LogH0 = N3.frac (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876) (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251) := rfl
  have hBridge8 : q11EdgeS003G038082P08LogP6 = N3.frac (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625) (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1434316829601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1434316829600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2533828457377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2533828457376 rfl
  have hInt15 : (0 : Int) * 2533828457377 ≤ (334805201825 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334805201825 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G038082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (334805201825 : Int) * (1086310879543924986134258498044159193163807119602923933278013053852562689250056810647303094406014006420296302241510339945523876 : Int) * (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) = (363702533270397068935340742984396086429637602964028861341267994330091844967830028381486121414552547913324149248270069258285480809536273700 : Int) * 2533828457377 * 1079959050766359879145426033871529354574777674730778848067990285229827561964017148695802075460666521789594199508965018345513251 := rfl
  have hBridge21 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0) = N3.frac (363702533270397068935340742984396086429637602964028861341267994330091844967830028381486121414552547913324149248270069258285480809536273700) (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (363702533270397068935340742984396086429637602964028861341267994330091844967830028381486121414552547913324149248270069258285480809536273700 : Int) * (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) = (727405066540794137870681485968792172859275205928057722682535988660183689935660056762972242829105095826648298496540138516570961619072547400 : Int) * 1 * 2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) = N3.frac (727405066540794137870681485968792172859275205928057722682535988660183689935660056762972242829105095826648298496540138516570961619072547400) (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (177461325912880762161333074234104723848175479309973624100675422424505198023541627730105524612200248426305462434754092636836344301197816685968689879398345599702817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (334805201825 : Int) * (1983838724401573184528386498307276039687595370396689377673650072208954977424573428359109257751889639982521360280868512601912021636962890625 : Int) * (177461325912880762161333074234104723848175479309973624100675422424505198023541627730105524612200248426305462434754092636836344301197816685968689879398345599702817 : Int) = (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 2533828457377 * 70036835128368311366683108038384933221903727117749360321942233827841556943428613787343275233557704756354075370465620365463756184903396798601867342721 := rfl
  have hBridge31 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) = N3.frac (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625) (177461325912880762161333074234104723848175479309973624100675422424505198023541627730105524612200248426305462434754092636836344301197816685968689879398345599702817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2533828457377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (334805201825 : Int) * (334805201825 : Int) * (6420286651413507505720129 : Int) = (112094523169078983330625 : Int) * 2533828457377 * 2533828457377 := rfl
  have hBridge36 : (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) = N3.frac (112094523169078983330625) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G038082P08LogY ^ 2) = (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogY) := pow_two q11EdgeS003G038082P08LogY
  have hBridge38 : (q11EdgeS003G038082P08LogY ^ 2) = N3.frac (112094523169078983330625) (6420286651413507505720129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6420286651413507505720129 - (112094523169078983330625 : Int) * 1) * (6420286651413507505720129 : Int) = (6308192128244428522389504 : Int) * 1 * 6420286651413507505720129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2)) = N3.frac (6308192128244428522389504) (6420286651413507505720129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (177461325912880762161333074234104723848175479309973624100675422424505198023541627730105524612200248426305462434754092636836344301197816685968689879398345599702817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6420286651413507505720129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (174362952929054983029174318348556128185267434645471160273544951791347176089915442723324692864799972220200862775910422179947587700456521601849893193011005533192192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6308192128244428522389504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 6420286651413507505720129 * (174362952929054983029174318348556128185267434645471160273544951791347176089915442723324692864799972220200862775910422179947587700456521601849893193011005533192192 : Int) = (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 177461325912880762161333074234104723848175479309973624100675422424505198023541627730105524612200248426305462434754092636836344301197816685968689879398345599702817 * (6308192128244428522389504 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))) = N3.frac (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625) (174362952929054983029174318348556128185267434645471160273544951791347176089915442723324692864799972220200862775910422179947587700456521601849893193011005533192192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (174362952929054983029174318348556128185267434645471160273544951791347176089915442723324692864799972220200862775910422179947587700456521601849893193011005533192192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * (87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 : Int) = (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 1 * 174362952929054983029174318348556128185267434645471160273544951791347176089915442723324692864799972220200862775910422179947587700456521601849893193011005533192192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2)))) = N3.frac (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625) (87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS003G038082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS003G038082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS003G038082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((717158414801 : Int) * 1099511627776 - (1434316829601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1434316829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1434316829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1434316829601 : Int) = (1 : Int) * 1099511627776 * (1434316829601 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) / q11EdgeS003G038082P08LogDown) = N3.frac (1) (1434316829601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((727405066540794137870681485968792172859275205928057722682535988660183689935660056762972242829105095826648298496540138516570961619072547400 : Int) * 87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 - (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627) * (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) = (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975 : Int) * 2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 * 87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) = N3.frac (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975) (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G038082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975 : Int) * 1 + (0 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) * (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) = (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 * 1 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogK : Rat) * L2.lo)) = N3.frac (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975) (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((727405066540794137870681485968792172859275205928057722682535988660183689935660056762972242829105095826648298496540138516570961619072547400 : Int) * 87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 + (664199524511519262393534409007372575333592077934599217403860061410344994788972625396303753618847356689474653501209721047970710285057127475738525390625 : Int) * 2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627) * (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) = (764768485821543970471810932100249572351275401030825578510041854847435442363521310471834515776540350397671370575244746913281501572533143595909210674404734054972225 : Int) * 2736430975633654882220679000450152575501981373355828442381856881236516199239002452261858200300215599546355627912628003316268345570642202627 * 87181476464527491514587159174278064092633717322735580136772475895673588044957721361662346432399986110100431387955211089973793850228260800924946596505502766596096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) = N3.frac (764768485821543970471810932100249572351275401030825578510041854847435442363521310471834515776540350397671370575244746913281501572533143595909210674404734054972225) (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1434316829601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((764768485821543970471810932100249572351275401030825578510041854847435442363521310471834515776540350397671370575244746913281501572533143595909210674404734054972225 : Int) * 1434316829601 + (1 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) * (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) = (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 * 1434316829601 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) / q11EdgeS003G038082P08LogDown)) = N3.frac (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593) (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G038082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593 : Int) * 1 + (0 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) * (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Int) = (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 * 1 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) / q11EdgeS003G038082P08LogDown)) + ((q11EdgeS003G038082P08LogK : Rat) * L2.hi)) = N3.frac (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593) (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (292274987333 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 ≤ (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 946774192558848047132016206280281314863181606733542306668552382019315363231654224086613525039684464559313991863075772446414189824624129273603535957768516619206656 rfl
  have hInt114 : (764768485777706801854050660782276301356788811058808501366358306498780678310438540815762322500384302658827445033739419782201659983367076717095440261005991379190975 : Int) * 1099511627776 < ((292274987333 : Int)+1) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1930214530770559172849360046470894800193731064916731837844939322537913042251950580848243907229515077074000243939446193522721007232908477156919701726913074678464511 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogK : Rat) * L2.lo))) = N3.frac (292274987333) 1099511627776 := root129_rdn_cert (292274987333 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((292274987351 : Int)-1) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 < (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2442870559988022224047557457160562327689364493922532778171353996960302387083332406153282778380531855104751165399728067209248381112870864512781440228093110012346367 rfl
  have hInt118 : (764768485823549795589354683881982017904230686294184073363462987464995625087559862897085627989042278026211759845738721075691363037221297552429476866276797250550593 : Int) * 1099511627776 ≤ (292274987351 : Int) * 2876988723329407219981376252751176115056912671650274144513491704557228405483604804934857432269199541633314235802521965969135197057532606430523237684681591297671168 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 434118163341384995933818795590613787367548177727741366342137707596926018400272398781574653888667686528563070402793898759886815944661741917741797456588481285324800 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) / q11EdgeS003G038082P08LogDown)) + ((q11EdgeS003G038082P08LogK : Rat) * L2.hi))) = N3.frac (292274987351) 1099511627776 := root129_rup_cert (292274987351 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G038082P08LogPositive.lo = N3.frac (292274987333) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G038082P08LogPositive.hi = N3.frac (292274987351) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (292274987333 : Int) * 1099511627776 = (292274987333 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogK : Rat) * L2.lo))) = q11EdgeS003G038082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (292274987351 : Int) * 1099511627776 = (292274987351 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P08LogY * q11EdgeS003G038082P08LogP6) / ((1 : Rat) - (q11EdgeS003G038082P08LogY ^ 2))))) + ((q11EdgeS003G038082P08LogUp - q11EdgeS003G038082P08LogDown) / q11EdgeS003G038082P08LogDown)) + ((q11EdgeS003G038082P08LogK : Rat) * L2.hi))) = q11EdgeS003G038082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G038082P08LogValue : QI := ⟨((292274987333 : Rat) / 1099511627776), ((292274987351 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P08LogValue_exact : logI q11EdgeS003G038082P08LogArgument = q11EdgeS003G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P08LogArgument q11EdgeS003G038082P08LogK q11EdgeS003G038082P08LogPositive q11EdgeS003G038082P08LogValue q11EdgeS003G038082P08LogK_exact q11EdgeS003G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08LogArgument = N3.frac (36501899380362095405145730392655539978148961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (36501899380362095405145730392655539978148961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36501899380362095405145730392655539978148960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P08LogPositive.lo = N3.frac (292274987333) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P08LogPositive.hi = N3.frac (292274987351) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P08LogValue.lo = N3.frac (292274987333) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P08LogValue.hi = N3.frac (292274987351) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (292274987333 : Int) * 1099511627776 = (292274987333 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P08LogPositive.lo = q11EdgeS003G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (292274987351 : Int) * 1099511627776 = (292274987351 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P08LogPositive.hi = q11EdgeS003G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P08AtanMagnitude : Rat := ((5376292890457707454031 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082P08AtanReduced : Rat := ((2756333458850000000000 : Rat) / 5376292890457707454031)
def q11EdgeS003G038082P08AtanRatio : Rat := ((136374027242292545969 : Rat) / 13508919239765414908062)
def q11EdgeS003G038082P08AtanDown : Rat := ((11099690953 : Rat) / 1099511627776)
def q11EdgeS003G038082P08AtanUp : Rat := ((5549845477 : Rat) / 549755813888)
def q11EdgeS003G038082P08AtanIndex : Nat := 2
theorem q11EdgeS003G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P08AtanArgument = q11EdgeS003G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P08AtanArgument = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (5376292890457707454031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5376292890457707454031 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P08AtanMagnitude = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5376292890457707454031 : Int) * 2756333458850000000000 = (5376292890457707454031 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P08AtanArgument = q11EdgeS003G038082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P08AtanMagnitude = q11EdgeS003G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P08AtanMagnitude = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (5376292890457707454031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619959431607707454030 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (5376292890457707454031 : Int) = (2756333458850000000000 : Int) * 1 * (5376292890457707454031 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P08AtanMagnitude) = N3.frac (2756333458850000000000) (5376292890457707454031) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P08AtanReduced = N3.frac (2756333458850000000000) (5376292890457707454031) := rfl
  have hInt14 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 5376292890457707454031 = (2756333458850000000000 : Int) * 5376292890457707454031 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P08AtanMagnitude) = q11EdgeS003G038082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P08AtanIndex_exact : atIdx q11EdgeS003G038082P08AtanReduced = q11EdgeS003G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P08AtanReduced = N3.frac (2756333458850000000000) (5376292890457707454031) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5376292890457707454031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5376292890457707454030 rfl
  have hInt12 : (1 : Int) * 5376292890457707454031 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16674374780342292545969 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (5376292890457707454031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5376292890457707454030 rfl
  have hInt24 : (3 : Int) * 5376292890457707454031 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5921788999426877637907 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (5376292890457707454031 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5376292890457707454030 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2756333458850000000000 : Int) * 8 < (5 : Int) * 5376292890457707454031 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4830796781488537270154 rfl
  have hBridge37 : q11EdgeS003G038082P08AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G038082P08AtanIndex]
theorem q11EdgeS003G038082P08AtanRatio_exact : (q11EdgeS003G038082P08AtanReduced - (q11EdgeS003G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P08AtanReduced * ((q11EdgeS003G038082P08AtanIndex : Rat) / 4)) = q11EdgeS003G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P08AtanReduced = N3.frac (2756333458850000000000) (5376292890457707454031) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G038082P08AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G038082P08AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10752585780915414908062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 2 - (1 : Int) * 5376292890457707454031) * (10752585780915414908062 : Int) = (136374027242292545969 : Int) * 5376292890457707454031 * 2 := rfl
  have hBridge16 : (q11EdgeS003G038082P08AtanReduced - ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (136374027242292545969) (10752585780915414908062) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (5376292890457707454031 : Int) = (1378166729425000000000 : Int) * 5376292890457707454031 * 2 := rfl
  have hBridge22 : (q11EdgeS003G038082P08AtanReduced * ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1378166729425000000000) (5376292890457707454031) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5376292890457707454031 + (1378166729425000000000 : Int) * 1) * (5376292890457707454031 : Int) = (6754459619882707454031 : Int) * 1 * 5376292890457707454031 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P08AtanReduced * ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6754459619882707454031) (5376292890457707454031) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (10752585780915414908062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5376292890457707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13508919239765414908062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6754459619882707454031 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (136374027242292545969 : Int) * 5376292890457707454031 * (13508919239765414908062 : Int) = (136374027242292545969 : Int) * 10752585780915414908062 * (6754459619882707454031 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P08AtanReduced - ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P08AtanReduced * ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (136374027242292545969) (13508919239765414908062) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P08AtanRatio = N3.frac (136374027242292545969) (13508919239765414908062) := rfl
  have hInt35 : (13508919239765414908062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (13508919239765414908062 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (136374027242292545969 : Int) * 13508919239765414908062 = (136374027242292545969 : Int) * 13508919239765414908062 := rfl
  have hBridge38 : ((q11EdgeS003G038082P08AtanReduced - ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P08AtanReduced * ((q11EdgeS003G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P08AtanDown_exact : rdn q11EdgeS003G038082P08AtanRatio = q11EdgeS003G038082P08AtanDown := by
  have hBridge1 : q11EdgeS003G038082P08AtanRatio = N3.frac (136374027242292545969) (13508919239765414908062) := rfl
  have hInt2 : 0 < (13508919239765414908062 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11099690953 : Int) * 13508919239765414908062 ≤ (136374027242292545969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9109831871059389071858 rfl
  have hInt4 : (136374027242292545969 : Int) * 1099511627776 < ((11099690953 : Int)+1) * 13508919239765414908062 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4399087368706025836203 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P08AtanRatio) = N3.frac (11099690953) 1099511627776 := root129_rdn_cert (11099690953 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11099690953 : Int) * 1099511627776 = (11099690953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P08AtanRatio) = q11EdgeS003G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P08AtanUp_exact : rup q11EdgeS003G038082P08AtanRatio = q11EdgeS003G038082P08AtanUp := by
  have hBridge1 : q11EdgeS003G038082P08AtanRatio = N3.frac (136374027242292545969) (13508919239765414908062) := rfl
  have hInt2 : 0 < (13508919239765414908062 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11099690954 : Int)-1) * 13508919239765414908062 < (136374027242292545969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9109831871059389071857 rfl
  have hInt4 : (136374027242292545969 : Int) * 1099511627776 ≤ (11099690954 : Int) * 13508919239765414908062 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4399087368706025836204 rfl
  have hBridge5 : (rup q11EdgeS003G038082P08AtanRatio) = N3.frac (11099690954) 1099511627776 := root129_rup_cert (11099690954 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P08AtanUp = N3.frac (5549845477) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11099690954 : Int) * 549755813888 = (5549845477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P08AtanRatio) = q11EdgeS003G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P08AtanH0 : Rat := ((8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G038082P08AtanH1 : Rat := ((2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G038082P08AtanH2 : Rat := ((1224335892468775356096985323012101118948514159487208679076205927664825338613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G038082P08AtanH3 : Rat := ((144677194405917582924167651299776073286991187552159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082P08AtanH4 : Rat := ((13297075187507651931334055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P08AtanP1 : Rat := ((123203139252110048209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P08AtanP2 : Rat := ((15179013521574819689139732509944304107681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P08AtanP3 : Rat := ((1870102116608243839750309908274987338056316291151413637193329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P08AtanP4 : Rat := ((230402451488151209108508450928558416731689751672934564908760254851041209643197761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P08AtanP5 : Rat := ((28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P08AtanP6 : Rat := ((3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P08AtanH6_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 6 0 = q11EdgeS003G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P08AtanH5_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 5 1 = q11EdgeS003G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-123203139252110048209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH6)) = q11EdgeS003G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 5 0 q11EdgeS003G038082P08AtanH6 q11EdgeS003G038082P08AtanH5 q11EdgeS003G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f0b02c53a99d8eec : q11EdgeS003G038082P08AtanH4 = N3.frac (13297075187507651931334055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanH4_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 4 2 = q11EdgeS003G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH4 = N3.frac (13297075187507651931334055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b02c53a99d8eec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-123203139252110048209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-123203139252110048209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH5) = N3.frac (-123203139252110048209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-123203139252110048209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297075187507651931334055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH5)) = N3.frac (13297075187507651931334055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297075187507651931334055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297075187507651931334055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH5)) = q11EdgeS003G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 4 1 q11EdgeS003G038082P08AtanH5 q11EdgeS003G038082P08AtanH4 q11EdgeS003G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3085781fec872d80 : q11EdgeS003G038082P08AtanH3 = N3.frac (144677194405917582924167651299776073286991187552159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanH3_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 3 3 = q11EdgeS003G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH3 = N3.frac (144677194405917582924167651299776073286991187552159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3085781fec872d80
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH4 = N3.frac (13297075187507651931334055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f0b02c53a99d8eec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-123203139252110048209 : Int) * (13297075187507651931334055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1638241405972282571021019876563665563733457495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH4) = N3.frac (-1638241405972282571021019876563665563733457495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1638241405972282571021019876563665563733457495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144677194405917582924167651299776073286991187552159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH4)) = N3.frac (144677194405917582924167651299776073286991187552159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144677194405917582924167651299776073286991187552159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144677194405917582924167651299776073286991187552159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH4)) = q11EdgeS003G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 3 2 q11EdgeS003G038082P08AtanH4 q11EdgeS003G038082P08AtanH3 q11EdgeS003G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cde52d030b8bc037 : q11EdgeS003G038082P08AtanH2 = N3.frac (1224335892468775356096985323012101118948514159487208679076205927664825338613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanH2_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 2 4 = q11EdgeS003G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH2 = N3.frac (1224335892468775356096985323012101118948514159487208679076205927664825338613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cde52d030b8bc037
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH3 = N3.frac (144677194405917582924167651299776073286991187552159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3085781fec872d80
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-123203139252110048209 : Int) * (144677194405917582924167651299776073286991187552159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-17824684528996860847969000548282503986436209519051780413433966192033231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH3) = N3.frac (-17824684528996860847969000548282503986436209519051780413433966192033231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-17824684528996860847969000548282503986436209519051780413433966192033231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224335892468775356096985323012101118948514159487208679076205927664825338613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH3)) = N3.frac (1224335892468775356096985323012101118948514159487208679076205927664825338613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224335892468775356096985323012101118948514159487208679076205927664825338613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224335892468775356096985323012101118948514159487208679076205927664825338613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH3)) = q11EdgeS003G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 2 3 q11EdgeS003G038082P08AtanH3 q11EdgeS003G038082P08AtanH2 q11EdgeS003G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b0ab3208a7e18f11 : q11EdgeS003G038082P08AtanH1 = N3.frac (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanH1_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 1 5 = q11EdgeS003G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH1 = N3.frac (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0ab3208a7e18f11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH2 = N3.frac (1224335892468775356096985323012101118948514159487208679076205927664825338613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cde52d030b8bc037
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-123203139252110048209 : Int) * (1224335892468775356096985323012101118948514159487208679076205927664825338613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-150842025451186964231303375284821904704015574023263487747471485299458907612250189118288179194117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH2) = N3.frac (-150842025451186964231303375284821904704015574023263487747471485299458907612250189118288179194117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-150842025451186964231303375284821904704015574023263487747471485299458907612250189118288179194117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH2)) = N3.frac (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH2)) = q11EdgeS003G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 1 4 q11EdgeS003G038082P08AtanH2 q11EdgeS003G038082P08AtanH1 q11EdgeS003G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d01510598ca47bc : q11EdgeS003G038082P08AtanH0 = N3.frac (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanH0_exact : hsum (-q11EdgeS003G038082P08AtanDown ^ 2) 0 6 = q11EdgeS003G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge8 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (-123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P08AtanH0 = N3.frac (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d01510598ca47bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P08AtanH1 = N3.frac (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_b0ab3208a7e18f11
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-123203139252110048209 : Int) * (2466914184463199958202018767250547870461419707747910685801085585549364324369027585087402922232551163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-303931571791425118807640768510895633483270660394696026777244927563672662974263626426337887359659191462356608612989017067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH1) = N3.frac (-303931571791425118807640768510895633483270660394696026777244927563672662974263626426337887359659191462356608612989017067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-303931571791425118807640768510895633483270660394696026777244927563672662974263626426337887359659191462356608612989017067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH1)) = N3.frac (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P08AtanDown ^ 2)) * q11EdgeS003G038082P08AtanH1)) = q11EdgeS003G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P08AtanDown ^ 2) 0 5 q11EdgeS003G038082P08AtanH1 q11EdgeS003G038082P08AtanH0 q11EdgeS003G038082P08AtanH1_exact hBridge33
theorem q11EdgeS003G038082P08AtanP0_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29093d49b34d63b5 : q11EdgeS003G038082P08AtanP1 = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP1_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP1 = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29093d49b34d63b5
  have hBridge2 : q11EdgeS003G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP0 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (123203139252110048209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (123203139252110048209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP0 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 0 q11EdgeS003G038082P08AtanP0 q11EdgeS003G038082P08AtanP1 q11EdgeS003G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c8fec50ef07a257f : q11EdgeS003G038082P08AtanP2 = N3.frac (15179013521574819689139732509944304107681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP2_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP2 = N3.frac (15179013521574819689139732509944304107681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8fec50ef07a257f
  have hBridge2 : q11EdgeS003G038082P08AtanP1 = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_29093d49b34d63b5
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (123203139252110048209 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15179013521574819689139732509944304107681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP1 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (15179013521574819689139732509944304107681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15179013521574819689139732509944304107681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15179013521574819689139732509944304107681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP1 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 1 q11EdgeS003G038082P08AtanP1 q11EdgeS003G038082P08AtanP2 q11EdgeS003G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1513a53734acc9e5 : q11EdgeS003G038082P08AtanP3 = N3.frac (1870102116608243839750309908274987338056316291151413637193329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP3_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP3 = N3.frac (1870102116608243839750309908274987338056316291151413637193329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1513a53734acc9e5
  have hBridge2 : q11EdgeS003G038082P08AtanP2 = N3.frac (15179013521574819689139732509944304107681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c8fec50ef07a257f
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15179013521574819689139732509944304107681 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1870102116608243839750309908274987338056316291151413637193329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP2 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (1870102116608243839750309908274987338056316291151413637193329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1870102116608243839750309908274987338056316291151413637193329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1870102116608243839750309908274987338056316291151413637193329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP2 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 2 q11EdgeS003G038082P08AtanP2 q11EdgeS003G038082P08AtanP3 q11EdgeS003G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d6bc31d9e2fe241b : q11EdgeS003G038082P08AtanP4 = N3.frac (230402451488151209108508450928558416731689751672934564908760254851041209643197761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP4_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP4 = N3.frac (230402451488151209108508450928558416731689751672934564908760254851041209643197761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6bc31d9e2fe241b
  have hBridge2 : q11EdgeS003G038082P08AtanP3 = N3.frac (1870102116608243839750309908274987338056316291151413637193329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1513a53734acc9e5
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1870102116608243839750309908274987338056316291151413637193329 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (230402451488151209108508450928558416731689751672934564908760254851041209643197761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP3 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (230402451488151209108508450928558416731689751672934564908760254851041209643197761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (230402451488151209108508450928558416731689751672934564908760254851041209643197761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (230402451488151209108508450928558416731689751672934564908760254851041209643197761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP3 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 3 q11EdgeS003G038082P08AtanP3 q11EdgeS003G038082P08AtanP4 q11EdgeS003G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_251c7f591967fa65 : q11EdgeS003G038082P08AtanP5 = N3.frac (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP5_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP5 = N3.frac (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_251c7f591967fa65
  have hBridge2 : q11EdgeS003G038082P08AtanP4 = N3.frac (230402451488151209108508450928558416731689751672934564908760254851041209643197761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d6bc31d9e2fe241b
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (230402451488151209108508450928558416731689751672934564908760254851041209643197761 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP4 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP4 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 4 q11EdgeS003G038082P08AtanP4 q11EdgeS003G038082P08AtanP5 q11EdgeS003G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1c1814cb6bb60cac : q11EdgeS003G038082P08AtanP6 = N3.frac (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanP6_exact : (q11EdgeS003G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P08AtanP6 = N3.frac (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c1814cb6bb60cac
  have hBridge2 : q11EdgeS003G038082P08AtanP5 = N3.frac (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_251c7f591967fa65
  have hBridge3 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11099690953 : Int) * (11099690953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (123203139252110048209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P08AtanDown ^ 2) = (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanDown) := pow_two q11EdgeS003G038082P08AtanDown
  have hBridge10 : (q11EdgeS003G038082P08AtanDown ^ 2) = N3.frac (123203139252110048209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28386305314722223420963217883053567161897071437335055250653283555738241983318159629964042214630860049 : Int) * (123203139252110048209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P08AtanP5 * (q11EdgeS003G038082P08AtanDown ^ 2)) = N3.frac (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P08AtanP5 * (q11EdgeS003G038082P08AtanDown ^ 2)) = q11EdgeS003G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P08AtanDown ^ 2) 5 q11EdgeS003G038082P08AtanP5 q11EdgeS003G038082P08AtanP6 q11EdgeS003G038082P08AtanP5_exact hBridge19
def q11EdgeS003G038082P08AtanSeries : QI := ⟨((120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979 : Rat) / (3465 * 2 ^ 520)), ((120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G038082P08AtanShifted : QI := ⟨((537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651 : Rat) / (330448150634765625 * 2 ^ 520)), ((107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS003G038082P08AtanPositive : QI := ⟨((248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Rat) / (66089630126953125 * 2 ^ 520)), ((1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G038082P08AtanValue : QI := ⟨((1206223574975 : Rat) / 1099511627776), ((1206223574977 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cefdf4fcd6ec1a6d : q11EdgeS003G038082P08AtanSeries.lo = N3.frac (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23b309b38187a768 : q11EdgeS003G038082P08AtanSeries.hi = N3.frac (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanSeries_exact : atser q11EdgeS003G038082P08AtanRatio = q11EdgeS003G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P08AtanRatio q11EdgeS003G038082P08AtanDown q11EdgeS003G038082P08AtanUp q11EdgeS003G038082P08AtanH0 q11EdgeS003G038082P08AtanP6 q11EdgeS003G038082P08AtanSeries
    q11EdgeS003G038082P08AtanDown_exact q11EdgeS003G038082P08AtanUp_exact q11EdgeS003G038082P08AtanH0_exact q11EdgeS003G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08AtanDown = N3.frac (11099690953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P08AtanUp = N3.frac (5549845477) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P08AtanH0 = N3.frac (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0d01510598ca47bc
  have hBridge7 : q11EdgeS003G038082P08AtanP6 = N3.frac (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1c1814cb6bb60cac
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11099690953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11099690953 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11099690953 : Int) * (8947191895999346838038952290221925248918947301492864775931457425485780337625380475765294811228317926733942134276957075530773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (99311064942778866992090114997374934047667912392664114547458770133769187643685721170034878567568803308776454345859451647638258741196669 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) = N3.frac (99311064942778866992090114997374934047667912392664114547458770133769187643685721170034878567568803308776454345859451647638258741196669) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11099690953 : Int) * (3497281926542633639891999510835840141205446137302210589581374036451910770667698027113897456066425967973591063092522102241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (38818748560135681181502686867505000283492333004542142708077173449714366200743505560892076293670223283760736465929719780196968725673 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) = N3.frac (38818748560135681181502686867505000283492333004542142708077173449714366200743505560892076293670223283760736465929719780196968725673) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (38818748560135681181502686867505000283492333004542142708077173449714366200743505560892076293670223283760736465929719780196968725673 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2986057581548898552423283605192692329499410231118626362159782573054951246211038889299390484128478714135441266609978444630536055821 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat)) = N3.frac (2986057581548898552423283605192692329499410231118626362159782573054951246211038889299390484128478714135441266609978444630536055821) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((99311064942778866992090114997374934047667912392664114547458770133769187643685721170034878567568803308776454345859451647638258741196669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (2986057581548898552423283605192692329499410231118626362159782573054951246211038889299390484128478714135441266609978444630536055821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) - ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat))) = N3.frac (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((99311064942778866992090114997374934047667912392664114547458770133769187643685721170034878567568803308776454345859451647638258741196669 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (2986057581548898552423283605192692329499410231118626362159782573054951246211038889299390484128478714135441266609978444630536055821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (120059710582750607799276242022731216151989197106408253310128773853704046996188455293810820438069989298307903553545480677813552354161567062094805088652138347509 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) + ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat))) = N3.frac (120059710582750607799276242022731216151989197106408253310128773853704046996188455293810820438069989298307903553545480677813552354161567062094805088652138347509) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5549845477 : Int) * 1099511627776 - (11099690953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082P08AtanUp - q11EdgeS003G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((120059710582750607799276242022731216151989197106408253310128773853704046996188455293810820438069989298307903553545480677813552354161567062094805088652138347509 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) + ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P08AtanUp - q11EdgeS003G038082P08AtanDown)) = N3.frac (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P08AtanSeries.lo = N3.frac (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cefdf4fcd6ec1a6d
  have hBridge52 : q11EdgeS003G038082P08AtanSeries.hi = N3.frac (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b309b38187a768
  have hInt53 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) - ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat))) = q11EdgeS003G038082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanH0) + ((q11EdgeS003G038082P08AtanDown * q11EdgeS003G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P08AtanUp - q11EdgeS003G038082P08AtanDown)) = q11EdgeS003G038082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_735e7adfe717bd21 : q11EdgeS003G038082P08AtanShifted.lo = N3.frac (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d40fb36a0c1c5ead : q11EdgeS003G038082P08AtanShifted.hi = N3.frac (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanShifted_exact : atanS q11EdgeS003G038082P08AtanReduced = q11EdgeS003G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P08AtanReduced q11EdgeS003G038082P08AtanRatio q11EdgeS003G038082P08AtanIndex q11EdgeS003G038082P08AtanSeries q11EdgeS003G038082P08AtanShifted
    q11EdgeS003G038082P08AtanIndex_exact q11EdgeS003G038082P08AtanRatio_exact q11EdgeS003G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P08AtanSeries.lo = N3.frac (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cefdf4fcd6ec1a6d
  have hBridge9 : q11EdgeS003G038082P08AtanSeries.hi = N3.frac (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23b309b38187a768
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (120059710582750607799276221329352176018122228813052869324770930422791145344107765526517589167257853055808400708769425667456063395553589454944183799037271507979 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G038082P08AtanSeries.lo) = N3.frac (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (120059710593567466526121155104468450553222518355827145874462898891431025861290368368821308311786849945422903233614280994149226302494294297823538997238433807349 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G038082P08AtanSeries.hi) = N3.frac (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P08AtanShifted.lo = N3.frac (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_735e7adfe717bd21
  have hBridge21 : q11EdgeS003G038082P08AtanShifted.hi = N3.frac (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d40fb36a0c1c5ead
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G038082P08AtanSeries.lo) = q11EdgeS003G038082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G038082P08AtanSeries.hi) = q11EdgeS003G038082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d447b8754d75089 : q11EdgeS003G038082P08AtanPositive.lo = N3.frac (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c74c0cf1699cc743 : q11EdgeS003G038082P08AtanPositive.hi = N3.frac (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P08AtanPositive_exact : atanP q11EdgeS003G038082P08AtanMagnitude = q11EdgeS003G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P08AtanMagnitude q11EdgeS003G038082P08AtanReduced q11EdgeS003G038082P08AtanShifted q11EdgeS003G038082P08AtanPositive
    q11EdgeS003G038082P08AtanReduced_exact q11EdgeS003G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08AtanMagnitude = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (5376292890457707454031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2619959431607707454030 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P08AtanShifted.lo = N3.frac (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_735e7adfe717bd21
  have hBridge24 : q11EdgeS003G038082P08AtanShifted.hi = N3.frac (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d40fb36a0c1c5ead
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (107466548445863234511475404035839625110083358286545740259999553920839672503174245421984770891920300678934525043226449252301922184160856048521075522979372070619512791924887137 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P08AtanShifted.hi) = N3.frac (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (537332742228284596521044108142179105864070123887678767837987265346410833797022187003594635336737215446072157810594562265004700569391846100547132047345183470851996208310810651 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P08AtanShifted.lo) = N3.frac (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P08AtanPositive.lo = N3.frac (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d447b8754d75089
  have hBridge46 : q11EdgeS003G038082P08AtanPositive.hi = N3.frac (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c74c0cf1699cc743
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P08AtanShifted.hi) = q11EdgeS003G038082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P08AtanShifted.lo) = q11EdgeS003G038082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P08AtanValue_exact : atanI q11EdgeS003G038082P08AtanArgument = q11EdgeS003G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P08AtanArgument q11EdgeS003G038082P08AtanMagnitude q11EdgeS003G038082P08AtanPositive q11EdgeS003G038082P08AtanValue
    q11EdgeS003G038082P08AtanMagnitude_exact q11EdgeS003G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08AtanArgument = N3.frac (5376292890457707454031) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (5376292890457707454031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5376292890457707454031 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P08AtanPositive.lo = N3.frac (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d447b8754d75089
  have hBridge10 : q11EdgeS003G038082P08AtanPositive.hi = N3.frac (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c74c0cf1699cc743
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1206223574975 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217134223995428956981550113273772657231107617098548928397249692735364503022567917306964133760330499202158025481795258336084029120381063436523803755935973094929320960487063552 rfl
  have hInt13 : (248862266607375179795801036392858812688830992697022360630581712643354437561205780002763012918847197036245118433663598354009296515219637726972828661307011685434101357800436127 : Int) * 1099511627776 < ((1206223574975 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9711745131773674610363932716379964017505676692235461513942399073697569068276029346446483637854658888398421728244654584854726758248794302071863206007783705070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P08AtanPositive.lo) = N3.frac (1206223574975) 1099511627776 := root129_rdn_cert (1206223574975 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1206223574977 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1085671127459740377850056829000319946656204624947883492487288884123215318823774578009949951977796834635171066874786184472223971110382292224036999135139755923461545326295384063 rfl
  have hInt17 : (1244311333037907475021009243229493148920299482179915552146134399819329326272657742415370835519371371796161325008810304718815304107761620599945857771052481752880966214364399589 : Int) * 1099511627776 ≤ (1206223574977 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 48558718176272780109513400950443159586861844006038457068671574922095041630445155257103135013128955817611169175413380132469808282766996468941335674579028076538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS003G038082P08AtanPositive.hi) = N3.frac (1206223574977) 1099511627776 := root129_rup_cert (1206223574977 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P08AtanValue.lo = N3.frac (1206223574975) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082P08AtanValue.hi = N3.frac (1206223574977) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1206223574975 : Int) * 1099511627776 = (1206223574975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P08AtanPositive.lo) = q11EdgeS003G038082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1206223574977 : Int) * 1099511627776 = (1206223574977 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P08AtanPositive.hi) = q11EdgeS003G038082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P08 : EV := ⟨⟨((-42555517391 : Rat) / 137438953472), ((-340444139117 : Rat) / 1099511627776)⟩, ⟨((292274987333 : Rat) / 2199023255552), ((292274987351 : Rat) / 2199023255552)⟩, ⟨((1206223574975 : Rat) / 1099511627776), ((1206223574977 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082P08AtU_exact : edge q11EdgeS003G038082P08U q11EdgeS003G038082Y = q11EdgeS003G038082P08 := by
  refine q11Edge082_exact q11EdgeS003G038082P08U q11EdgeS003G038082Y q11EdgeS003G038082P08LogArgument q11EdgeS003G038082P08AtanArgument q11EdgeS003G038082P08LogValue q11EdgeS003G038082P08AtanValue q11EdgeS003G038082P08
    q11EdgeS003G038082P08LogArgument_exact q11EdgeS003G038082P08AtanArgument_exact q11EdgeS003G038082P08LogValue_exact q11EdgeS003G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P08U = N3.frac (5376292890457707454031) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (5376292890457707454031 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5376292890457707454031 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P08LogValue.lo = N3.frac (292274987333) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P08LogValue.hi = N3.frac (292274987351) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (292274987333 : Int) * (2199023255552 : Int) = (292274987333 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) = N3.frac (292274987333) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (292274987351 : Int) * (2199023255552 : Int) = (292274987351 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) = N3.frac (292274987351) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P08AtanValue.lo = N3.frac (1206223574975) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082P08AtanValue.hi = N3.frac (1206223574977) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((292274987333 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1906748268219 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1906748268219) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5376292890457707454031 : Int) * (-1906748268219 : Int) * (11632281946111866904061086269440000 : Int) = (-10251237158318355558234536800740789 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10251237158318355558234536800740789) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1206223574975 : Int) * (9087720270399896018797723648 : Int) = (5194928747745709456685546875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.lo) = N3.frac (5194928747745709456685546875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10251237158318355558234536800740789 : Int) * 9087720270399896018797723648 + (5194928747745709456685546875 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-3601728361203847453677036800740789 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.lo)) = N3.frac (-3601728361203847453677036800740789) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((292274987351 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1906748268201 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1906748268201) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5376292890457707454031 : Int) * (-1906748268201 : Int) * (11632281946111866904061086269440000 : Int) = (-10251237158221582286206298066568231 : Int) * 5289749399758814845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (-10251237158221582286206298066568231) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1206223574977 : Int) * (9087720270399896018797723648 : Int) = (5194928747754322998744453125 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.hi) = N3.frac (5194928747754322998744453125) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11632281946111866904061086269440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10251237158221582286206298066568231 : Int) * 9087720270399896018797723648 + (5194928747754322998744453125 : Int) * 11632281946111866904061086269440000) * (11632281946111866904061086269440000 : Int) = (-3601728361096048847813398066568231 : Int) * 11632281946111866904061086269440000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.hi)) = N3.frac (-3601728361096048847813398066568231) (11632281946111866904061086269440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-340444139128 : Int) * 11632281946111866904061086269440000 ≤ (-3601728361203847453677036800740789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4003814191559592749281578619764736 rfl
  have hInt80 : (-3601728361203847453677036800740789 : Int) * 1099511627776 < ((-340444139128 : Int)+1) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7628467754552274154779507649675263 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.lo))) = N3.frac (-340444139128) 1099511627776 := root129_rdn_cert (-340444139128 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11632281946111866904061086269440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-340444139117 : Int)-1) * 11632281946111866904061086269440000 < (-3601728361096048847813398066568231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6206815335553806609144118975135743 rfl
  have hInt84 : (-3601728361096048847813398066568231 : Int) * 1099511627776 ≤ (-340444139117 : Int) * 11632281946111866904061086269440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5425466610558060294916967294304256 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.hi))) = N3.frac (-340444139117) 1099511627776 := root129_rup_cert (-340444139117 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P08.g.lo = N3.frac (-42555517391) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-340444139128 : Int) * 137438953472 = (-42555517391 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.lo))) = q11EdgeS003G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P08.g.hi = N3.frac (-340444139117) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-340444139117 : Int) * 1099511627776 = (-340444139117 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P08AtanValue.hi))) = q11EdgeS003G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P08.l.lo = N3.frac (292274987333) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (292274987333 : Int) * 2199023255552 = (292274987333 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.lo) = q11EdgeS003G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P08.l.hi = N3.frac (292274987351) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (292274987351 : Int) * 2199023255552 = (292274987351 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P08LogValue.hi) = q11EdgeS003G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P08.a.lo = N3.frac (1206223574975) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1206223574975 : Int) * 1099511627776 = (1206223574975 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082P08AtanValue.lo = q11EdgeS003G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P08.a.hi = N3.frac (1206223574977) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1206223574977 : Int) * 1099511627776 = (1206223574977 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082P08AtanValue.hi = q11EdgeS003G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P08_exact : edge (q11EdgeS003G038082X - pinnedEdge 8) q11EdgeS003G038082Y = q11EdgeS003G038082P08 := by
  rw [q11EdgeS003G038082P08U_exact]
  exact q11EdgeS003G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
