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
def q11EdgeS003G038082F00U : Rat := ((14633354340035633432781 : Rat) / 5289749399758814845000)
def q11EdgeS003G038082F00LogArgument : Rat := ((221732433377415713539793658980611758045393961 : Rat) / 27981448712248741942157856278992374025000000)
def q11EdgeS003G038082F00AtanArgument : Rat := ((14633354340035633432781 : Rat) / 2756333458850000000000)
theorem q11EdgeS003G038082F00U_exact : q11EdgeS003G038082X + frequencyEdge 0 = q11EdgeS003G038082F00U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 2 + (1 : Int) * 5289749399758814845000) * (5289749399758814845000 : Int) = (14633354340035633432781 : Int) * 5289749399758814845000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G038082X + frequencyEdge 0) = N3.frac (14633354340035633432781) (5289749399758814845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082F00U = N3.frac (14633354340035633432781) (5289749399758814845000) := rfl
  have hInt9 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14633354340035633432781 : Int) * 5289749399758814845000 = (14633354340035633432781 : Int) * 5289749399758814845000 := rfl
  have hBridge12 : (q11EdgeS003G038082X + frequencyEdge 0) = q11EdgeS003G038082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082F00LogArgument_exact : q11EdgeS003G038082F00U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082F00LogArgument := by
  have hBridge1 : q11EdgeS003G038082F00U = N3.frac (14633354340035633432781) (5289749399758814845000) := rfl
  have hInt2 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14633354340035633432781 : Int) * (14633354340035633432781 : Int) * (27981448712248741942157856278992374025000000 : Int) = (214135059241039708896471158980611758045393961 : Int) * 5289749399758814845000 * 5289749399758814845000 := rfl
  have hBridge6 : (q11EdgeS003G038082F00U * q11EdgeS003G038082F00U) = N3.frac (214135059241039708896471158980611758045393961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00U ^ 2) = (q11EdgeS003G038082F00U * q11EdgeS003G038082F00U) := pow_two q11EdgeS003G038082F00U
  have hBridge8 : (q11EdgeS003G038082F00U ^ 2) = N3.frac (214135059241039708896471158980611758045393961) (27981448712248741942157856278992374025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((214135059241039708896471158980611758045393961 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 27981448712248741942157856278992374025000000) * (27981448712248741942157856278992374025000000 : Int) = (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082F00U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082F00LogArgument = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := rfl
  have hInt23 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 = (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 := rfl
  have hBridge26 : ((q11EdgeS003G038082F00U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082F00AtanArgument_exact : q11EdgeS003G038082F00U / q11EdgeS003G038082Y = q11EdgeS003G038082F00AtanArgument := by
  have hBridge1 : q11EdgeS003G038082F00U = N3.frac (14633354340035633432781) (5289749399758814845000) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14633354340035633432781 : Int) * 1057949879951762969 * (2756333458850000000000 : Int) = (14633354340035633432781 : Int) * 5289749399758814845000 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082F00U / q11EdgeS003G038082Y) = N3.frac (14633354340035633432781) (2756333458850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082F00AtanArgument = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hInt10 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14633354340035633432781 : Int) * 2756333458850000000000 = (14633354340035633432781 : Int) * 2756333458850000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082F00U / q11EdgeS003G038082Y) = q11EdgeS003G038082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082F00LogK : Int := 3
def q11EdgeS003G038082F00LogDown : Rat := ((1089102780473 : Rat) / 1099511627776)
def q11EdgeS003G038082F00LogUp : Rat := ((544551390237 : Rat) / 549755813888)
def q11EdgeS003G038082F00LogY : Rat := ((-10408847303 : Rat) / 2188614408249)
theorem q11EdgeS003G038082F00LogK_exact : logRed q11EdgeS003G038082F00LogArgument = q11EdgeS003G038082F00LogK := by
  have hBridge1 : q11EdgeS003G038082F00LogArgument = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := rfl
  have hInt2 : (27981448712248741942157856278992374025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7645952316399818550952443862000840435088359 : Int) * 221732433377415713539793658980611758045393961 + (60588557441662643882193340654115609093607440 : Int) * 27981448712248741942157856278992374025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082F00LogArgument.num = (221732433377415713539793658980611758045393961 : Int) ∧ q11EdgeS003G038082F00LogArgument.den = (27981448712248741942157856278992374025000000 : Nat) := N3.canonical hInt2 (-7645952316399818550952443862000840435088359) (60588557441662643882193340654115609093607440) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 221732433377415713539793658980611758045393961 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (221732433377415713539793658980611758045393961 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 221732433377415713539793658980611758045393961 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 27981448712248741942157856278992374025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (27981448712248741942157856278992374025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 27981448712248741942157856278992374025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (223851589697989935537262850231938992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (221732433377415713539793658980611758045393961 : Int) * 1 * (223851589697989935537262850231938992200000000 : Int) = (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082F00LogArgument / pow2z (3 : Int)) = N3.frac (221732433377415713539793658980611758045393961) (223851589697989935537262850231938992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (223851589697989935537262850231938992200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223851589697989935537262850231938992199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (221732433377415713539793658980611758045393961 : Int) * 3 ≤ (4 : Int) * 223851589697989935537262850231938992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230209058659712601529670423985920694663818117 rfl
  have hBridge42 : (q11EdgeS003G038082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (223851589697989935537262850231938992200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 223851589697989935537262850231938992199999999 rfl
  have hInt45 : (2 : Int) * 223851589697989935537262850231938992200000000 ≤ (221732433377415713539793658980611758045393961 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217494120736267269544855276477957289736181883 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS003G038082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 221732433377415713539793658980611758045393961 : Int) - (Nat.log2 27981448712248741942157856278992374025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS003G038082F00LogDown_exact : rdn (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK) = q11EdgeS003G038082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogArgument = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223851589697989935537262850231938992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221732433377415713539793658980611758045393961 : Int) * 1 * (223851589697989935537262850231938992200000000 : Int) = (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK) = N3.frac (221732433377415713539793658980611758045393961) (223851589697989935537262850231938992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (223851589697989935537262850231938992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1089102780473 : Int) * 223851589697989935537262850231938992200000000 ≤ (221732433377415713539793658980611758045393961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153823417576045649481745557650718847710260736 rfl
  have hInt18 : (221732433377415713539793658980611758045393961 : Int) * 1099511627776 < ((1089102780473 : Int)+1) * 223851589697989935537262850231938992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70028172121944286055517292581220144489739263 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK)) = N3.frac (1089102780473) 1099511627776 := root129_rdn_cert (1089102780473 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F00LogDown = N3.frac (1089102780473) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1089102780473 : Int) * 1099511627776 = (1089102780473 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK)) = q11EdgeS003G038082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F00LogUp_exact : rup (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK) = q11EdgeS003G038082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G038082F00LogK]
  have hBridge8 : pow2z q11EdgeS003G038082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogArgument = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := rfl
  have hInt10 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (223851589697989935537262850231938992200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (221732433377415713539793658980611758045393961 : Int) * 1 * (223851589697989935537262850231938992200000000 : Int) = (221732433377415713539793658980611758045393961 : Int) * 27981448712248741942157856278992374025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK) = N3.frac (221732433377415713539793658980611758045393961) (223851589697989935537262850231938992200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (223851589697989935537262850231938992200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1089102780474 : Int)-1) * 223851589697989935537262850231938992200000000 < (221732433377415713539793658980611758045393961 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153823417576045649481745557650718847710260735 rfl
  have hInt18 : (221732433377415713539793658980611758045393961 : Int) * 1099511627776 ≤ (1089102780474 : Int) * 223851589697989935537262850231938992200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70028172121944286055517292581220144489739264 rfl
  have hBridge19 : (rup (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK)) = N3.frac (1089102780474) 1099511627776 := root129_rup_cert (1089102780474 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082F00LogUp = N3.frac (544551390237) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1089102780474 : Int) * 549755813888 = (544551390237 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082F00LogArgument / pow2z q11EdgeS003G038082F00LogK)) = q11EdgeS003G038082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082F00LogY_exact : logCoordinate q11EdgeS003G038082F00LogDown = q11EdgeS003G038082F00LogY := by
  have hBridge1 : q11EdgeS003G038082F00LogDown = N3.frac (1089102780473) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1089102780473 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-10408847303 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082F00LogDown - (1 : Rat)) = N3.frac (-10408847303) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1089102780473 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2188614408249 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082F00LogDown + (1 : Rat)) = N3.frac (2188614408249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-10408847303 : Int) * 1099511627776 * (2188614408249 : Int) = (-10408847303 : Int) * 1099511627776 * (2188614408249 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082F00LogDown - (1 : Rat)) / (q11EdgeS003G038082F00LogDown + (1 : Rat))) = N3.frac (-10408847303) (2188614408249) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082F00LogDown = ((q11EdgeS003G038082F00LogDown - (1 : Rat)) / (q11EdgeS003G038082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082F00LogDown = N3.frac (-10408847303) (2188614408249) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt23 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-10408847303 : Int) * 2188614408249 = (-10408847303 : Int) * 2188614408249 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082F00LogDown = q11EdgeS003G038082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082F00LogH0 : Rat := ((323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684 : Rat) / 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795)
def q11EdgeS003G038082F00LogH1 : Rat := ((22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121 : Rat) / 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795)
def q11EdgeS003G038082F00LogH2 : Rat := ((2820928060644665780692684755881459470434828796409873979640168169236508913184 : Rat) / 14104412425763153985918457249649003654651543288701410964286088181834436376795)
def q11EdgeS003G038082F00LogH3 : Rat := ((84131006892199631306581195226565553738468461488285 : Rat) / 588906687838291958254412837748183671160427791961359)
def q11EdgeS003G038082F00LogH4 : Rat := ((1951531052032071087595196 : Rat) / 17563454435982108277235337)
def q11EdgeS003G038082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F00LogP1 : Rat := ((108344102177170373809 : Rat) / 4790033027995120439246001)
def q11EdgeS003G038082F00LogP2 : Rat := ((11738444476577134134070190391620793168481 : Rat) / 22944416409284102269652448223955207967289394492001)
def q11EdgeS003G038082F00LogP3 : Rat := ((1271791227771314227340744582304332314694064676098852286714129 : Rat) / 109904512408544057033130835711550677828453584067803202319112375442865738001)
def q11EdgeS003G038082F00LogP4 : Rat := ((137791078729684228552307623406287701008359964856356676372745004690174679251847361 : Rat) / 526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001)
def q11EdgeS003G038082F00LogP5 : Rat := ((14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049 : Rat) / 2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001)
def q11EdgeS003G038082F00LogP6 : Rat := ((1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641 : Rat) / 12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001)
theorem q11EdgeS003G038082F00LogH6_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 6 0 = q11EdgeS003G038082F00LogH6 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082F00LogH5_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 5 1 = q11EdgeS003G038082F00LogH5 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4790033027995120439246001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH6)) = q11EdgeS003G038082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 5 0 q11EdgeS003G038082F00LogH6 q11EdgeS003G038082F00LogH5 q11EdgeS003G038082F00LogH6_exact hBridge32
theorem q11EdgeS003G038082F00LogH4_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 4 2 = q11EdgeS003G038082F00LogH4 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH4 = N3.frac (1951531052032071087595196) (17563454435982108277235337) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52690363307946324831706011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (1 : Int) * (52690363307946324831706011 : Int) = (108344102177170373809 : Int) * 4790033027995120439246001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH5) = N3.frac (108344102177170373809) (52690363307946324831706011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52690363307946324831706011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17563454435982108277235337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52690363307946324831706011 + (108344102177170373809 : Int) * 9) * (17563454435982108277235337 : Int) = (1951531052032071087595196 : Int) * 9 * 52690363307946324831706011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH5)) = N3.frac (1951531052032071087595196) (17563454435982108277235337) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17563454435982108277235337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17563454435982108277235337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1951531052032071087595196 : Int) * 17563454435982108277235337 = (1951531052032071087595196 : Int) * 17563454435982108277235337 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH5)) = q11EdgeS003G038082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 4 1 q11EdgeS003G038082F00LogH5 q11EdgeS003G038082F00LogH4 q11EdgeS003G038082F00LogH5_exact hBridge32
theorem q11EdgeS003G038082F00LogH3_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 3 3 = q11EdgeS003G038082F00LogH3 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH3 = N3.frac (84131006892199631306581195226565553738468461488285) (588906687838291958254412837748183671160427791961359) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH4 = N3.frac (1951531052032071087595196) (17563454435982108277235337) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17563454435982108277235337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (84129526834041708322058976821169095880061113137337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (1951531052032071087595196 : Int) * (84129526834041708322058976821169095880061113137337 : Int) = (211436879703283503174057913779694058192621564 : Int) * 4790033027995120439246001 * 17563454435982108277235337 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH4) = N3.frac (211436879703283503174057913779694058192621564) (84129526834041708322058976821169095880061113137337) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (84129526834041708322058976821169095880061113137337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (588906687838291958254412837748183671160427791961359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 84129526834041708322058976821169095880061113137337 + (211436879703283503174057913779694058192621564 : Int) * 7) * (588906687838291958254412837748183671160427791961359 : Int) = (84131006892199631306581195226565553738468461488285 : Int) * 7 * 84129526834041708322058976821169095880061113137337 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH4)) = N3.frac (84131006892199631306581195226565553738468461488285) (588906687838291958254412837748183671160427791961359) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (588906687838291958254412837748183671160427791961359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (588906687838291958254412837748183671160427791961359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (84131006892199631306581195226565553738468461488285 : Int) * 588906687838291958254412837748183671160427791961359 = (84131006892199631306581195226565553738468461488285 : Int) * 588906687838291958254412837748183671160427791961359 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH4)) = q11EdgeS003G038082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 3 2 q11EdgeS003G038082F00LogH4 q11EdgeS003G038082F00LogH3 q11EdgeS003G038082F00LogH4_exact hBridge32
theorem q11EdgeS003G038082F00LogH2_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 2 4 = q11EdgeS003G038082F00LogH2 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH2 = N3.frac (2820928060644665780692684755881459470434828796409873979640168169236508913184) (14104412425763153985918457249649003654651543288701410964286088181834436376795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH3 = N3.frac (84131006892199631306581195226565553738468461488285) (588906687838291958254412837748183671160427791961359) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (588906687838291958254412837748183671160427791961359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2820882485152630797183691449929800730930308657740282192857217636366887275359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (84131006892199631306581195226565553738468461488285 : Int) * (2820882485152630797183691449929800730930308657740282192857217636366887275359 : Int) = (9115098406996701798661190331747900904027733918357356590106573924327565 : Int) * 4790033027995120439246001 * 588906687838291958254412837748183671160427791961359 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH3) = N3.frac (9115098406996701798661190331747900904027733918357356590106573924327565) (2820882485152630797183691449929800730930308657740282192857217636366887275359) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2820882485152630797183691449929800730930308657740282192857217636366887275359 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14104412425763153985918457249649003654651543288701410964286088181834436376795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2820882485152630797183691449929800730930308657740282192857217636366887275359 + (9115098406996701798661190331747900904027733918357356590106573924327565 : Int) * 5) * (14104412425763153985918457249649003654651543288701410964286088181834436376795 : Int) = (2820928060644665780692684755881459470434828796409873979640168169236508913184 : Int) * 5 * 2820882485152630797183691449929800730930308657740282192857217636366887275359 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH3)) = N3.frac (2820928060644665780692684755881459470434828796409873979640168169236508913184) (14104412425763153985918457249649003654651543288701410964286088181834436376795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14104412425763153985918457249649003654651543288701410964286088181834436376795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14104412425763153985918457249649003654651543288701410964286088181834436376795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2820928060644665780692684755881459470434828796409873979640168169236508913184 : Int) * 14104412425763153985918457249649003654651543288701410964286088181834436376795 = (2820928060644665780692684755881459470434828796409873979640168169236508913184 : Int) * 14104412425763153985918457249649003654651543288701410964286088181834436376795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH3)) = q11EdgeS003G038082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 2 3 q11EdgeS003G038082F00LogH3 q11EdgeS003G038082F00LogH2 q11EdgeS003G038082F00LogH3_exact hBridge32
theorem q11EdgeS003G038082F00LogH1_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 1 5 = q11EdgeS003G038082F00LogH1 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH1 = N3.frac (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121) (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH2 = N3.frac (2820928060644665780692684755881459470434828796409873979640168169236508913184) (14104412425763153985918457249649003654651543288701410964286088181834436376795) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14104412425763153985918457249649003654651543288701410964286088181834436376795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (2820928060644665780692684755881459470434828796409873979640168169236508913184 : Int) * (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) = (305630918036932734091990725732259717924971161140190421890135233576344633669171899046969608397856 : Int) * 4790033027995120439246001 * 14104412425763153985918457249649003654651543288701410964286088181834436376795 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH2) = N3.frac (305630918036932734091990725732259717924971161140190421890135233576344633669171899046969608397856) (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 + (305630918036932734091990725732259717924971161140190421890135233576344633669171899046969608397856 : Int) * 3) * (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) = (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121 : Int) * 3 * 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH2)) = N3.frac (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121) (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121 : Int) * 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 = (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121 : Int) * 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH2)) = q11EdgeS003G038082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 1 4 q11EdgeS003G038082F00LogH2 q11EdgeS003G038082F00LogH1 q11EdgeS003G038082F00LogH2_exact hBridge32
theorem q11EdgeS003G038082F00LogH0_exact : hsum (q11EdgeS003G038082F00LogY ^ 2) 0 6 = q11EdgeS003G038082F00LogH0 := by
  have hBridge1 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt2 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge6 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge8 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082F00LogH0 = N3.frac (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684) (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082F00LogH1 = N3.frac (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121) (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795) := rfl
  have hInt19 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (108344102177170373809 : Int) * (22520506084208131052956854464175148360913914985827909243074645464195227305468137351858467968319380121 : Int) * (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) = (2439964012269032821337938252075374300046711452395019516387199799727066236478439778063277467491047819215593687536733650889 : Int) * 4790033027995120439246001 * 67560601359870282360668287420348248303587970044000307157958265986884952882503404539878262996132946795 := rfl
  have hBridge23 : ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH1) = N3.frac (2439964012269032821337938252075374300046711452395019516387199799727066236478439778063277467491047819215593687536733650889) (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 + (2439964012269032821337938252075374300046711452395019516387199799727066236478439778063277467491047819215593687536733650889 : Int) * 1) * (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) = (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684 : Int) * 1 * 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH1)) = N3.frac (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684) (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684 : Int) * 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 = (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684 : Int) * 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082F00LogY ^ 2) * q11EdgeS003G038082F00LogH1)) = q11EdgeS003G038082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 0 5 q11EdgeS003G038082F00LogH1 q11EdgeS003G038082F00LogH0 q11EdgeS003G038082F00LogH1_exact hBridge32
theorem q11EdgeS003G038082F00LogP0_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F00LogP0 := by
  have hBridge1 : q11EdgeS003G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082F00LogP1_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F00LogP1 := by
  have hBridge1 : q11EdgeS003G038082F00LogP1 = N3.frac (108344102177170373809) (4790033027995120439246001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (108344102177170373809 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 1 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP0 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108344102177170373809 : Int) * 4790033027995120439246001 = (108344102177170373809 : Int) * 4790033027995120439246001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP0 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 0 q11EdgeS003G038082F00LogP0 q11EdgeS003G038082F00LogP1 q11EdgeS003G038082F00LogP0_exact hBridge19
theorem q11EdgeS003G038082F00LogP2_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F00LogP2 := by
  have hBridge1 : q11EdgeS003G038082F00LogP2 = N3.frac (11738444476577134134070190391620793168481) (22944416409284102269652448223955207967289394492001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP1 = N3.frac (108344102177170373809) (4790033027995120439246001) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22944416409284102269652448223955207967289394492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108344102177170373809 : Int) * (108344102177170373809 : Int) * (22944416409284102269652448223955207967289394492001 : Int) = (11738444476577134134070190391620793168481 : Int) * 4790033027995120439246001 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP1 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (11738444476577134134070190391620793168481) (22944416409284102269652448223955207967289394492001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22944416409284102269652448223955207967289394492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22944416409284102269652448223955207967289394492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11738444476577134134070190391620793168481 : Int) * 22944416409284102269652448223955207967289394492001 = (11738444476577134134070190391620793168481 : Int) * 22944416409284102269652448223955207967289394492001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP1 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 1 q11EdgeS003G038082F00LogP1 q11EdgeS003G038082F00LogP2 q11EdgeS003G038082F00LogP1_exact hBridge19
theorem q11EdgeS003G038082F00LogP3_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F00LogP3 := by
  have hBridge1 : q11EdgeS003G038082F00LogP3 = N3.frac (1271791227771314227340744582304332314694064676098852286714129) (109904512408544057033130835711550677828453584067803202319112375442865738001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP2 = N3.frac (11738444476577134134070190391620793168481) (22944416409284102269652448223955207967289394492001) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (22944416409284102269652448223955207967289394492001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109904512408544057033130835711550677828453584067803202319112375442865738001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11738444476577134134070190391620793168481 : Int) * (108344102177170373809 : Int) * (109904512408544057033130835711550677828453584067803202319112375442865738001 : Int) = (1271791227771314227340744582304332314694064676098852286714129 : Int) * 22944416409284102269652448223955207967289394492001 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP2 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (1271791227771314227340744582304332314694064676098852286714129) (109904512408544057033130835711550677828453584067803202319112375442865738001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109904512408544057033130835711550677828453584067803202319112375442865738001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109904512408544057033130835711550677828453584067803202319112375442865738001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1271791227771314227340744582304332314694064676098852286714129 : Int) * 109904512408544057033130835711550677828453584067803202319112375442865738001 = (1271791227771314227340744582304332314694064676098852286714129 : Int) * 109904512408544057033130835711550677828453584067803202319112375442865738001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP2 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 2 q11EdgeS003G038082F00LogP2 q11EdgeS003G038082F00LogP3 q11EdgeS003G038082F00LogP2_exact hBridge19
theorem q11EdgeS003G038082F00LogP4_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F00LogP4 := by
  have hBridge1 : q11EdgeS003G038082F00LogP4 = N3.frac (137791078729684228552307623406287701008359964856356676372745004690174679251847361) (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP3 = N3.frac (1271791227771314227340744582304332314694064676098852286714129) (109904512408544057033130835711550677828453584067803202319112375442865738001) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (109904512408544057033130835711550677828453584067803202319112375442865738001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1271791227771314227340744582304332314694064676098852286714129 : Int) * (108344102177170373809 : Int) * (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 : Int) = (137791078729684228552307623406287701008359964856356676372745004690174679251847361 : Int) * 109904512408544057033130835711550677828453584067803202319112375442865738001 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP3 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (137791078729684228552307623406287701008359964856356676372745004690174679251847361) (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137791078729684228552307623406287701008359964856356676372745004690174679251847361 : Int) * 526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 = (137791078729684228552307623406287701008359964856356676372745004690174679251847361 : Int) * 526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP3 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 3 q11EdgeS003G038082F00LogP3 q11EdgeS003G038082F00LogP4 q11EdgeS003G038082F00LogP3_exact hBridge19
theorem q11EdgeS003G038082F00LogP5_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F00LogP5 := by
  have hBridge1 : q11EdgeS003G038082F00LogP5 = N3.frac (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049) (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP4 = N3.frac (137791078729684228552307623406287701008359964856356676372745004690174679251847361) (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137791078729684228552307623406287701008359964856356676372745004690174679251847361 : Int) * (108344102177170373809 : Int) * (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 : Int) = (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049 : Int) * 526446244362625576836376265613103233534451714628573822010064410287415217266260295115934516852984001 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP4 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049) (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049 : Int) * 2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 = (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049 : Int) * 2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP4 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 4 q11EdgeS003G038082F00LogP4 q11EdgeS003G038082F00LogP5 q11EdgeS003G038082F00LogP4_exact hBridge19
theorem q11EdgeS003G038082F00LogP6_exact : (q11EdgeS003G038082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F00LogP6 := by
  have hBridge1 : q11EdgeS003G038082F00LogP6 = N3.frac (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641) (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001) := rfl
  have hBridge2 : q11EdgeS003G038082F00LogP5 = N3.frac (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049) (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001) := rfl
  have hBridge3 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hInt4 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge8 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge10 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge9.trans hBridge8
  have hInt11 : (2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14928850712991435412146033122852554667847644753763884300940490150934834547075140321171295402180168049 : Int) * (108344102177170373809 : Int) * (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 : Int) = (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641 : Int) * 2521694897960966495410712029059182127723934947031859765774025811626904400339554068560488885321837079457410371615447356230001 * 4790033027995120439246001 := rfl
  have hBridge15 : (q11EdgeS003G038082F00LogP5 * (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641) (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641 : Int) * 12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 = (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641 : Int) * 12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 := rfl
  have hBridge19 : (q11EdgeS003G038082F00LogP5 * (q11EdgeS003G038082F00LogY ^ 2)) = q11EdgeS003G038082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00LogY ^ 2) 5 q11EdgeS003G038082F00LogP5 q11EdgeS003G038082F00LogP6 q11EdgeS003G038082F00LogP5_exact hBridge19
def q11EdgeS003G038082F00LogPositive : QI := ⟨((142244482793 : Rat) / 68719476736), ((1137955862345 : Rat) / 549755813888)⟩
theorem q11EdgeS003G038082F00LogPositive_exact : logPos q11EdgeS003G038082F00LogArgument q11EdgeS003G038082F00LogK = q11EdgeS003G038082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082F00LogArgument q11EdgeS003G038082F00LogK q11EdgeS003G038082F00LogDown q11EdgeS003G038082F00LogUp q11EdgeS003G038082F00LogY q11EdgeS003G038082F00LogH0 q11EdgeS003G038082F00LogP6 q11EdgeS003G038082F00LogPositive
    q11EdgeS003G038082F00LogDown_exact q11EdgeS003G038082F00LogUp_exact q11EdgeS003G038082F00LogY_exact q11EdgeS003G038082F00LogH0_exact q11EdgeS003G038082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00LogDown = N3.frac (1089102780473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082F00LogUp = N3.frac (544551390237) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082F00LogY = N3.frac (-10408847303) (2188614408249) := rfl
  have hBridge7 : q11EdgeS003G038082F00LogH0 = N3.frac (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684) (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795) := rfl
  have hBridge8 : q11EdgeS003G038082F00LogP6 = N3.frac (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641) (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1089102780473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1089102780472 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2188614408249 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2188614408248 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-10408847303 : Int) * 1 < (0 : Int) * 2188614408249 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10408847302 rfl
  have hBridge16 : q11EdgeS003G038082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082F00LogY) = N3.frac (10408847303) (2188614408249) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-10408847303) (2188614408249))
  have hInt18 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-10408847303 : Int) * (323619951869002969277196048334180448432205031580541064960516366358585791776479250571707470227103249578186879951003280783167684 : Int) * (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) = (-3368510663208661366059933947105491803378887921310144691295018581458925649626725626148778509578336456874446393007985271324026675400156252 : Int) * 2188614408249 * 323617511904990700244374710395928373057904984869088669940999979158786064710242772131929406949635758530367664357315744049516795 := rfl
  have hBridge22 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0) = N3.frac (-3368510663208661366059933947105491803378887921310144691295018581458925649626725626148778509578336456874446393007985271324026675400156252) (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-3368510663208661366059933947105491803378887921310144691295018581458925649626725626148778509578336456874446393007985271324026675400156252 : Int) * (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) = (-6737021326417322732119867894210983606757775842620289382590037162917851299253451252297557019156672913748892786015970542648053350800312504 : Int) * 1 * 708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) = N3.frac (-6737021326417322732119867894210983606757775842620289382590037162917851299253451252297557019156672913748892786015970542648053350800312504) (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26436277481273424226605653897260224363976081032819655476074969419032154350329103058058577397846791761431850776293570969739356063491757104544430256193070315932249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10408847303 : Int) * (1617452927036066864779410636143108381166144074554734219101880302164332399826240272126165406838985872603020364807768228641 : Int) * (26436277481273424226605653897260224363976081032819655476074969419032154350329103058058577397846791761431850776293570969739356063491757104544430256193070315932249 : Int) = (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 2188614408249 * 12079001847759814604361071199150361087903265380464287977190069614451622954101766537619923011116095572950254917004529513910258519383786645170375476001 := rfl
  have hBridge32 : ((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) = N3.frac (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223) (26436277481273424226605653897260224363976081032819655476074969419032154350329103058058577397846791761431850776293570969739356063491757104544430256193070315932249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2188614408249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-10408847303 : Int) * (-10408847303 : Int) * (4790033027995120439246001 : Int) = (108344102177170373809 : Int) * 2188614408249 * 2188614408249 := rfl
  have hBridge37 : (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) = N3.frac (108344102177170373809) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082F00LogY ^ 2) = (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogY) := pow_two q11EdgeS003G038082F00LogY
  have hBridge39 : (q11EdgeS003G038082F00LogY ^ 2) = N3.frac (108344102177170373809) (4790033027995120439246001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4790033027995120439246001 - (108344102177170373809 : Int) * 1) * (4790033027995120439246001 : Int) = (4789924683892943268872192 : Int) * 1 * 4790033027995120439246001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2)) = N3.frac (4789924683892943268872192) (4790033027995120439246001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26436277481273424226605653897260224363976081032819655476074969419032154350329103058058577397846791761431850776293570969739356063491757104544430256193070315932249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4790033027995120439246001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26435679528246404298116781758110985959248899234548963029235313860199008442308110746944161153386174908020845947582203962863837837660726158826255616525623055351808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4789924683892943268872192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 4790033027995120439246001 * (26435679528246404298116781758110985959248899234548963029235313860199008442308110746944161153386174908020845947582203962863837837660726158826255616525623055351808 : Int) = (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 26436277481273424226605653897260224363976081032819655476074969419032154350329103058058577397846791761431850776293570969739356063491757104544430256193070315932249 * (4789924683892943268872192 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))) = N3.frac (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223) (26435679528246404298116781758110985959248899234548963029235313860199008442308110746944161153386174908020845947582203962863837837660726158826255616525623055351808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26435679528246404298116781758110985959248899234548963029235313860199008442308110746944161153386174908020845947582203962863837837660726158826255616525623055351808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * (13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 : Int) = (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 1 * 26435679528246404298116781758110985959248899234548963029235313860199008442308110746944161153386174908020845947582203962863837837660726158826255616525623055351808 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2)))) = N3.frac (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223) (13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G038082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G038082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((544551390237 : Int) * 1099511627776 - (1089102780473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1089102780473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1089102780473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1089102780473 : Int) = (1 : Int) * 1099511627776 * (1089102780473 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) / q11EdgeS003G038082F00LogDown) = N3.frac (1) (1089102780473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-6737021326417322732119867894210983606757775842620289382590037162917851299253451252297557019156672913748892786015970542648053350800312504 : Int) * 13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 - (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955) * (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) = (-48404737120979267938546060713692997118777238710809574578935281161209847824897828149232058041026919991853889189564187583441554194686137563032727523779873532244007 : Int) * 708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 * 13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) = N3.frac (-48404737120979267938546060713692997118777238710809574578935281161209847824897828149232058041026919991853889189564187583441554194686137563032727523779873532244007) (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-48404737120979267938546060713692997118777238710809574578935281161209847824897828149232058041026919991853889189564187583441554194686137563032727523779873532244007 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) * (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Int) = (1004562323106898881836089958001950392744876321160784875846194083141870213971582569642634234173326900774291720210783931788949887014819099874036148109834685423656968424638757269129 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogK : Rat) * L2.lo)) = N3.frac (1004562323106898881836089958001950392744876321160784875846194083141870213971582569642634234173326900774291720210783931788949887014819099874036148109834685423656968424638757269129) (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-6737021326417322732119867894210983606757775842620289382590037162917851299253451252297557019156672913748892786015970542648053350800312504 : Int) * 13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 + (16835820537308820369186834089947707995337914745338476202380417865412036362726878725150422870707875855299050113883414440138960205223 : Int) * 708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955) * (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) = (-48404737120979267938546060700729415305049447026535712329675546004799653470987201473399136284659651992554192571198361972996489786105868975342498404872874174222297 : Int) * 708273949316954934125190296484205524699116033070927798094832143129927895824995406378652027149718573802030879623790846056984343243312041955 * 13217839764123202149058390879055492979624449617274481514617656930099504221154055373472080576693087454010422973791101981431918918830363079413127808262811527675904 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) = N3.frac (-48404737120979267938546060700729415305049447026535712329675546004799653470987201473399136284659651992554192571198361972996489786105868975342498404872874174222297) (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1089102780473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48404737120979267938546060700729415305049447026535712329675546004799653470987201473399136284659651992554192571198361972996489786105868975342498404872874174222297 : Int) * 1089102780473 + (1 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) * (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) = (-48404737116306735280997133242875678304330793828519368876774851976724755303149559656198828762488966169825777282750129003217861484242570456383296422020207442169817 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 * 1089102780473 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) / q11EdgeS003G038082F00LogDown)) = N3.frac (-48404737116306735280997133242875678304330793828519368876774851976724755303149559656198828762488966169825777282750129003217861484242570456383296422020207442169817) (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48404737116306735280997133242875678304330793828519368876774851976724755303149559656198828762488966169825777282750129003217861484242570456383296422020207442169817 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040) * (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Int) = (1004562323107344489276353280107203575851929017994166461929952119611562169411258059282612467191627041896956015881569318312159051753013783892667444024771584174610294899643291734391 : Int) * 5088868309187432827387480488436364797155413102650675383127797918088309125144311318786751022026838669794012844909574262851288783749689785574054206181182438155223040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) / q11EdgeS003G038082F00LogDown)) + ((q11EdgeS003G038082F00LogK : Rat) * L2.hi)) = N3.frac (1004562323107344489276353280107203575851929017994166461929952119611562169411258059282612467191627041896956015881569318312159051753013783892667444024771584174610294899643291734391) (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2275911724688 : Int) * 485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 ≤ (1004562323106898881836089958001950392744876321160784875846194083141870213971582569642634234173326900774291720210783931788949887014819099874036148109834685423656968424638757269129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 446082496529326504995761710313361495054703055604260576662479056327350370886809048106503836624254073178991710598502621211224849798529931389439393851954768467994389757779303727104 rfl
  have hInt115 : (1004562323106898881836089958001950392744876321160784875846194083141870213971582569642634234173326900774291720210783931788949887014819099874036148109834685423656968424638757269129 : Int) * 1099511627776 < ((2275911724688 : Int)+1) * 485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39229804075248921810447900476544510533390997916960143926948693124125642787384459925985083780832317296664116438314382310817308685899407597344034929667397036005610242220696272895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogK : Rat) * L2.lo))) = N3.frac (2275911724688) 1099511627776 := root129_rdn_cert (2275911724688 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2275911724690 : Int)-1) * 485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 < (1004562323107344489276353280107203575851929017994166461929952119611562169411258059282612467191627041896956015881569318312159051753013783892667444024771584174610294899643291734391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450720757917773048205882658164351450548637371580507610185625721645929744474906731233432678530303501685126028048727542302960596229369875411264743056325827298186256639094650044415 rfl
  have hInt119 : (1004562323107344489276353280107203575851929017994166461929952119611562169411258059282612467191627041896956015881569318312159051753013783892667444024771584174610294899643291734391 : Int) * 1099511627776 ≤ (2275911724690 : Int) * 485312300604575426806209610789906005588094053521220720589427749451476013674193508032488920405086390475655827036817003522042158484429338986783428781622165504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34591542686802378600326952625554555039456681940713110403802027805546269199286776799056241874782888790529798988089461219081562255059463575518685725296338205813743360905349955584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) / q11EdgeS003G038082F00LogDown)) + ((q11EdgeS003G038082F00LogK : Rat) * L2.hi))) = N3.frac (2275911724690) 1099511627776 := root129_rup_cert (2275911724690 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082F00LogPositive.lo = N3.frac (142244482793) (68719476736) := rfl
  have hBridge122 : q11EdgeS003G038082F00LogPositive.hi = N3.frac (1137955862345) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2275911724688 : Int) * 68719476736 = (142244482793 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogK : Rat) * L2.lo))) = q11EdgeS003G038082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2275911724690 : Int) * 549755813888 = (1137955862345 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082F00LogY * q11EdgeS003G038082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082F00LogY) * q11EdgeS003G038082F00LogP6) / ((1 : Rat) - (q11EdgeS003G038082F00LogY ^ 2))))) + ((q11EdgeS003G038082F00LogUp - q11EdgeS003G038082F00LogDown) / q11EdgeS003G038082F00LogDown)) + ((q11EdgeS003G038082F00LogK : Rat) * L2.hi))) = q11EdgeS003G038082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082F00LogValue : QI := ⟨((142244482793 : Rat) / 68719476736), ((1137955862345 : Rat) / 549755813888)⟩
theorem q11EdgeS003G038082F00LogValue_exact : logI q11EdgeS003G038082F00LogArgument = q11EdgeS003G038082F00LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082F00LogArgument q11EdgeS003G038082F00LogK q11EdgeS003G038082F00LogPositive q11EdgeS003G038082F00LogValue q11EdgeS003G038082F00LogK_exact q11EdgeS003G038082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00LogArgument = N3.frac (221732433377415713539793658980611758045393961) (27981448712248741942157856278992374025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt7 : (0 : Int) * 27981448712248741942157856278992374025000000 < (221732433377415713539793658980611758045393961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 221732433377415713539793658980611758045393960 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F00LogPositive.lo = N3.frac (142244482793) (68719476736) := rfl
  have hBridge10 : q11EdgeS003G038082F00LogPositive.hi = N3.frac (1137955862345) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G038082F00LogValue.lo = N3.frac (142244482793) (68719476736) := rfl
  have hBridge12 : q11EdgeS003G038082F00LogValue.hi = N3.frac (1137955862345) (549755813888) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (142244482793 : Int) * 68719476736 = (142244482793 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS003G038082F00LogPositive.lo = q11EdgeS003G038082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1137955862345 : Int) * 549755813888 = (1137955862345 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G038082F00LogPositive.hi = q11EdgeS003G038082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082F00AtanMagnitude : Rat := ((14633354340035633432781 : Rat) / 2756333458850000000000)
def q11EdgeS003G038082F00AtanReduced : Rat := ((2756333458850000000000 : Rat) / 14633354340035633432781)
def q11EdgeS003G038082F00AtanRatio : Rat := ((-3608020504635633432781 : Rat) / 61289750818992533731124)
def q11EdgeS003G038082F00AtanDown : Rat := ((-16181581933 : Rat) / 274877906944)
def q11EdgeS003G038082F00AtanUp : Rat := ((-64726327731 : Rat) / 1099511627776)
def q11EdgeS003G038082F00AtanIndex : Nat := 1
theorem q11EdgeS003G038082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082F00AtanArgument = q11EdgeS003G038082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082F00AtanArgument = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (0 : Int) * 2756333458850000000000 ≤ (14633354340035633432781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14633354340035633432781 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082F00AtanMagnitude = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14633354340035633432781 : Int) * 2756333458850000000000 = (14633354340035633432781 : Int) * 2756333458850000000000 := rfl
  have hBridge11 : q11EdgeS003G038082F00AtanArgument = q11EdgeS003G038082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082F00AtanMagnitude = q11EdgeS003G038082F00AtanReduced := by
  have hBridge1 : q11EdgeS003G038082F00AtanMagnitude = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt5 : (1 : Int) * 2756333458850000000000 < (14633354340035633432781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11877020881185633432780 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2756333458850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2756333458850000000000 * (14633354340035633432781 : Int) = (2756333458850000000000 : Int) * 1 * (14633354340035633432781 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082F00AtanMagnitude) = N3.frac (2756333458850000000000) (14633354340035633432781) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082F00AtanReduced = N3.frac (2756333458850000000000) (14633354340035633432781) := rfl
  have hInt14 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2756333458850000000000 : Int) * 14633354340035633432781 = (2756333458850000000000 : Int) * 14633354340035633432781 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082F00AtanMagnitude) = q11EdgeS003G038082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082F00AtanIndex_exact : atIdx q11EdgeS003G038082F00AtanReduced = q11EdgeS003G038082F00AtanIndex := by
  have hBridge1 : q11EdgeS003G038082F00AtanReduced = N3.frac (2756333458850000000000) (14633354340035633432781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14633354340035633432781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14633354340035633432780 rfl
  have hInt12 : (1 : Int) * 14633354340035633432781 ≤ (2756333458850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7417313330764366567219 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14633354340035633432781 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14633354340035633432780 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (2756333458850000000000 : Int) * 8 < (3 : Int) * 14633354340035633432781 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21849395349306900298342 rfl
  have hBridge25 : q11EdgeS003G038082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082F00AtanIndex]
theorem q11EdgeS003G038082F00AtanRatio_exact : (q11EdgeS003G038082F00AtanReduced - (q11EdgeS003G038082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082F00AtanReduced * ((q11EdgeS003G038082F00AtanIndex : Rat) / 4)) = q11EdgeS003G038082F00AtanRatio := by
  have hBridge1 : q11EdgeS003G038082F00AtanReduced = N3.frac (2756333458850000000000) (14633354340035633432781) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58533417360142533731124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2756333458850000000000 : Int) * 4 - (1 : Int) * 14633354340035633432781) * (58533417360142533731124 : Int) = (-3608020504635633432781 : Int) * 14633354340035633432781 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082F00AtanReduced - ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-3608020504635633432781) (58533417360142533731124) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2756333458850000000000 : Int) * (1 : Int) * (14633354340035633432781 : Int) = (689083364712500000000 : Int) * 14633354340035633432781 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082F00AtanReduced * ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (689083364712500000000) (14633354340035633432781) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14633354340035633432781 + (689083364712500000000 : Int) * 1) * (14633354340035633432781 : Int) = (15322437704748133432781 : Int) * 1 * 14633354340035633432781 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082F00AtanReduced * ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15322437704748133432781) (14633354340035633432781) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58533417360142533731124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14633354340035633432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61289750818992533731124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15322437704748133432781 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-3608020504635633432781 : Int) * 14633354340035633432781 * (61289750818992533731124 : Int) = (-3608020504635633432781 : Int) * 58533417360142533731124 * (15322437704748133432781 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082F00AtanReduced - ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F00AtanReduced * ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-3608020504635633432781) (61289750818992533731124) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082F00AtanRatio = N3.frac (-3608020504635633432781) (61289750818992533731124) := rfl
  have hInt35 : (61289750818992533731124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (61289750818992533731124 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-3608020504635633432781 : Int) * 61289750818992533731124 = (-3608020504635633432781 : Int) * 61289750818992533731124 := rfl
  have hBridge38 : ((q11EdgeS003G038082F00AtanReduced - ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082F00AtanReduced * ((q11EdgeS003G038082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082F00AtanDown_exact : rdn q11EdgeS003G038082F00AtanRatio = q11EdgeS003G038082F00AtanDown := by
  have hBridge1 : q11EdgeS003G038082F00AtanRatio = N3.frac (-3608020504635633432781) (61289750818992533731124) := rfl
  have hInt2 : 0 < (61289750818992533731124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-64726327732 : Int) * 61289750818992533731124 ≤ (-3608020504635633432781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21615878891912804205712 rfl
  have hInt4 : (-3608020504635633432781 : Int) * 1099511627776 < ((-64726327732 : Int)+1) * 61289750818992533731124 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39673871927079729525411 rfl
  have hBridge5 : (rdn q11EdgeS003G038082F00AtanRatio) = N3.frac (-64726327732) 1099511627776 := root129_rdn_cert (-64726327732 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64726327732 : Int) * 274877906944 = (-16181581933 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082F00AtanRatio) = q11EdgeS003G038082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082F00AtanUp_exact : rup q11EdgeS003G038082F00AtanRatio = q11EdgeS003G038082F00AtanUp := by
  have hBridge1 : q11EdgeS003G038082F00AtanRatio = N3.frac (-3608020504635633432781) (61289750818992533731124) := rfl
  have hInt2 : 0 < (61289750818992533731124 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-64726327731 : Int)-1) * 61289750818992533731124 < (-3608020504635633432781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21615878891912804205711 rfl
  have hInt4 : (-3608020504635633432781 : Int) * 1099511627776 ≤ (-64726327731 : Int) * 61289750818992533731124 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39673871927079729525412 rfl
  have hBridge5 : (rup q11EdgeS003G038082F00AtanRatio) = N3.frac (-64726327731) 1099511627776 := root129_rup_cert (-64726327731 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082F00AtanUp = N3.frac (-64726327731) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-64726327731 : Int) * 1099511627776 = (-64726327731 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082F00AtanRatio) = q11EdgeS003G038082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082F00AtanH0 : Rat := ((774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503 : Rat) / (315 * 2 ^ 380))
def q11EdgeS003G038082F00AtanH1 : Rat := ((3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233 : Rat) / (315 * 2 ^ 304))
def q11EdgeS003G038082F00AtanH2 : Rat := ((27108538220778029545936479191565458513702240501090923902203065673176823 : Rat) / (315 * 2 ^ 228))
def q11EdgeS003G038082F00AtanH3 : Rat := ((51242819213001013851796614324750389276753115629 : Rat) / (63 * 2 ^ 152))
def q11EdgeS003G038082F00AtanH4 : Rat := ((75343628058215275405645 : Rat) / (9 * 2 ^ 76))
def q11EdgeS003G038082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082F00AtanP1 : Rat := ((261843593854392016489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G038082F00AtanP2 : Rat := ((68562067642583800585975727794139647887121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G038082F00AtanP3 : Rat := ((17952538193622065376829781885224751630162958700894739442738169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G038082F00AtanP4 : Rat := ((4700757119426236590694554994308149582401695782022011130617264170214525359557668641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G038082F00AtanP5 : Rat := ((1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G038082F00AtanP6 : Rat := ((322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G038082F00AtanH6_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 6 0 = q11EdgeS003G038082F00AtanH6 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082F00AtanH5_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 5 1 = q11EdgeS003G038082F00AtanH5 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-261843593854392016489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH6)) = q11EdgeS003G038082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 5 0 q11EdgeS003G038082F00AtanH6 q11EdgeS003G038082F00AtanH5 q11EdgeS003G038082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6db62fad6dfc4652 : q11EdgeS003G038082F00AtanH4 = N3.frac (75343628058215275405645) (((9 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanH4_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 4 2 = q11EdgeS003G038082F00AtanH4 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH4 = N3.frac (75343628058215275405645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6db62fad6dfc4652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-261843593854392016489 : Int) * (1 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (-23803963077672001499 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH5) = N3.frac (-23803963077672001499) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 76 : Nat) : Int) + (-23803963077672001499 : Int) * 9) * (((9 * 2 ^ 76 : Nat) : Int) : Int) = (75343628058215275405645 : Int) * 9 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH5)) = N3.frac (75343628058215275405645) (((9 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (75343628058215275405645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) = (75343628058215275405645 : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH5)) = q11EdgeS003G038082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 4 1 q11EdgeS003G038082F00AtanH5 q11EdgeS003G038082F00AtanH4 q11EdgeS003G038082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3eba686da850e566 : q11EdgeS003G038082F00AtanH3 = N3.frac (51242819213001013851796614324750389276753115629) (((63 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanH3_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 3 3 = q11EdgeS003G038082F00AtanH3 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH3 = N3.frac (51242819213001013851796614324750389276753115629) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3eba686da850e566
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH4 = N3.frac (75343628058215275405645) (((9 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6db62fad6dfc4652
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-261843593854392016489 : Int) * (75343628058215275405645 : Int) * (((9 * 2 ^ 152 : Nat) : Int) : Int) = (-19728246344791695185954367918776519003680405 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((9 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH4) = N3.frac (-19728246344791695185954367918776519003680405) (((9 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 152 : Nat) : Int) + (-19728246344791695185954367918776519003680405 : Int) * 7) * (((63 * 2 ^ 152 : Nat) : Int) : Int) = (51242819213001013851796614324750389276753115629 : Int) * 7 * ((9 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH4)) = N3.frac (51242819213001013851796614324750389276753115629) (((63 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (51242819213001013851796614324750389276753115629 : Int) * ((63 * 2 ^ 152 : Nat) : Int) = (51242819213001013851796614324750389276753115629 : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH4)) = q11EdgeS003G038082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 3 2 q11EdgeS003G038082F00AtanH4 q11EdgeS003G038082F00AtanH3 q11EdgeS003G038082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6d4904456ddceb07 : q11EdgeS003G038082F00AtanH2 = N3.frac (27108538220778029545936479191565458513702240501090923902203065673176823) (((315 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanH2_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 2 4 = q11EdgeS003G038082F00AtanH2 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH2 = N3.frac (27108538220778029545936479191565458513702240501090923902203065673176823) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d4904456ddceb07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH3 = N3.frac (51242819213001013851796614324750389276753115629) (((63 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3eba686da850e566
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-261843593854392016489 : Int) * (51242819213001013851796614324750389276753115629 : Int) * (((63 * 2 ^ 228 : Nat) : Int) : Int) = (-13417603941963073417574403230065841064800215365994631749874691606581 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((63 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH3) = N3.frac (-13417603941963073417574403230065841064800215365994631749874691606581) (((63 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 228 : Nat) : Int) + (-13417603941963073417574403230065841064800215365994631749874691606581 : Int) * 5) * (((315 * 2 ^ 228 : Nat) : Int) : Int) = (27108538220778029545936479191565458513702240501090923902203065673176823 : Int) * 5 * ((63 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH3)) = N3.frac (27108538220778029545936479191565458513702240501090923902203065673176823) (((315 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (27108538220778029545936479191565458513702240501090923902203065673176823 : Int) * ((315 * 2 ^ 228 : Nat) : Int) = (27108538220778029545936479191565458513702240501090923902203065673176823 : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH3)) = q11EdgeS003G038082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 2 3 q11EdgeS003G038082F00AtanH3 q11EdgeS003G038082F00AtanH2 q11EdgeS003G038082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41f228965f0a9dce : q11EdgeS003G038082F00AtanH1 = N3.frac (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233) (((315 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanH1_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 1 5 = q11EdgeS003G038082F00AtanH1 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH1 = N3.frac (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41f228965f0a9dce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH2 = N3.frac (27108538220778029545936479191565458513702240501090923902203065673176823) (((315 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6d4904456ddceb07
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-261843593854392016489 : Int) * (27108538220778029545936479191565458513702240501090923902203065673176823 : Int) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (-7098197071867665146287835203509924464306835005117698032886751608618908968708281041628634447 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH2) = N3.frac (-7098197071867665146287835203509924464306835005117698032886751608618908968708281041628634447) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 304 : Nat) : Int) + (-7098197071867665146287835203509924464306835005117698032886751608618908968708281041628634447 : Int) * 3) * (((315 * 2 ^ 304 : Nat) : Int) : Int) = (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233 : Int) * 3 * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH2)) = N3.frac (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233) (((315 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233 : Int) * ((315 * 2 ^ 304 : Nat) : Int) = (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233 : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH2)) = q11EdgeS003G038082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 1 4 q11EdgeS003G038082F00AtanH2 q11EdgeS003G038082F00AtanH1 q11EdgeS003G038082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0255a64b143d59e : q11EdgeS003G038082F00AtanH0 = N3.frac (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503) (((315 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanH0_exact : hsum (-q11EdgeS003G038082F00AtanDown ^ 2) 0 6 = q11EdgeS003G038082F00AtanH0 := by
  have hBridge1 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge8 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (-261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082F00AtanH0 = N3.frac (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e0255a64b143d59e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082F00AtanH1 = N3.frac (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233) (((315 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_41f228965f0a9dce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-261843593854392016489 : Int) * (3415122243170068959784700921324245386102160066353655203035829203306741674633697385346478957233 : Int) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (-894227881603723746386310821989587997372660012473238401896595536665773548738365648452325049556767094375308861814937 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((315 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH1) = N3.frac (-894227881603723746386310821989587997372660012473238401896595536665773548738365648452325049556767094375308861814937) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 380 : Nat) : Int) + (-894227881603723746386310821989587997372660012473238401896595536665773548738365648452325049556767094375308861814937 : Int) * 1) * (((315 * 2 ^ 380 : Nat) : Int) : Int) = (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503 : Int) * 1 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH1)) = N3.frac (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503) (((315 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503 : Int) * ((315 * 2 ^ 380 : Nat) : Int) = (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503 : Int) * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082F00AtanDown ^ 2)) * q11EdgeS003G038082F00AtanH1)) = q11EdgeS003G038082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082F00AtanDown ^ 2) 0 5 q11EdgeS003G038082F00AtanH1 q11EdgeS003G038082F00AtanH0 q11EdgeS003G038082F00AtanH1_exact hBridge33
theorem q11EdgeS003G038082F00AtanP0_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082F00AtanP0 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9924f264b9cf768f : q11EdgeS003G038082F00AtanP1 = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP1_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082F00AtanP1 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP1 = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9924f264b9cf768f
  have hBridge2 : q11EdgeS003G038082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP0 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (261843593854392016489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (261843593854392016489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP0 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 0 q11EdgeS003G038082F00AtanP0 q11EdgeS003G038082F00AtanP1 q11EdgeS003G038082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a4abc5e2bf3eea96 : q11EdgeS003G038082F00AtanP2 = N3.frac (68562067642583800585975727794139647887121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP2_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082F00AtanP2 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP2 = N3.frac (68562067642583800585975727794139647887121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4abc5e2bf3eea96
  have hBridge2 : q11EdgeS003G038082F00AtanP1 = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9924f264b9cf768f
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (261843593854392016489 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (68562067642583800585975727794139647887121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP1 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (68562067642583800585975727794139647887121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68562067642583800585975727794139647887121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (68562067642583800585975727794139647887121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP1 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 1 q11EdgeS003G038082F00AtanP1 q11EdgeS003G038082F00AtanP2 q11EdgeS003G038082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_eb7ad9d175162961 : q11EdgeS003G038082F00AtanP3 = N3.frac (17952538193622065376829781885224751630162958700894739442738169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP3_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082F00AtanP3 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP3 = N3.frac (17952538193622065376829781885224751630162958700894739442738169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb7ad9d175162961
  have hBridge2 : q11EdgeS003G038082F00AtanP2 = N3.frac (68562067642583800585975727794139647887121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a4abc5e2bf3eea96
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68562067642583800585975727794139647887121 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (17952538193622065376829781885224751630162958700894739442738169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP2 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (17952538193622065376829781885224751630162958700894739442738169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17952538193622065376829781885224751630162958700894739442738169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (17952538193622065376829781885224751630162958700894739442738169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP2 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 2 q11EdgeS003G038082F00AtanP2 q11EdgeS003G038082F00AtanP3 q11EdgeS003G038082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1f73778f01c30180 : q11EdgeS003G038082F00AtanP4 = N3.frac (4700757119426236590694554994308149582401695782022011130617264170214525359557668641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP4_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082F00AtanP4 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP4 = N3.frac (4700757119426236590694554994308149582401695782022011130617264170214525359557668641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1f73778f01c30180
  have hBridge2 : q11EdgeS003G038082F00AtanP3 = N3.frac (17952538193622065376829781885224751630162958700894739442738169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_eb7ad9d175162961
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17952538193622065376829781885224751630162958700894739442738169 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (4700757119426236590694554994308149582401695782022011130617264170214525359557668641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP3 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (4700757119426236590694554994308149582401695782022011130617264170214525359557668641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4700757119426236590694554994308149582401695782022011130617264170214525359557668641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (4700757119426236590694554994308149582401695782022011130617264170214525359557668641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP3 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 3 q11EdgeS003G038082F00AtanP3 q11EdgeS003G038082F00AtanP4 q11EdgeS003G038082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_86807a01356165ec : q11EdgeS003G038082F00AtanP5 = N3.frac (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP5_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082F00AtanP5 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP5 = N3.frac (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86807a01356165ec
  have hBridge2 : q11EdgeS003G038082F00AtanP4 = N3.frac (4700757119426236590694554994308149582401695782022011130617264170214525359557668641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1f73778f01c30180
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4700757119426236590694554994308149582401695782022011130617264170214525359557668641 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP4 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP4 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 4 q11EdgeS003G038082F00AtanP4 q11EdgeS003G038082F00AtanP5 q11EdgeS003G038082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_30abf45cec78a28c : q11EdgeS003G038082F00AtanP6 = N3.frac (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanP6_exact : (q11EdgeS003G038082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082F00AtanP6 := by
  have hBridge1 : q11EdgeS003G038082F00AtanP6 = N3.frac (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_30abf45cec78a28c
  have hBridge2 : q11EdgeS003G038082F00AtanP5 = N3.frac (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86807a01356165ec
  have hBridge3 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-16181581933 : Int) * (-16181581933 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (261843593854392016489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082F00AtanDown ^ 2) = (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanDown) := pow_two q11EdgeS003G038082F00AtanDown
  have hBridge10 : (q11EdgeS003G038082F00AtanDown ^ 2) = N3.frac (261843593854392016489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1230863137987185241667137920661657810496955432012016326341728641830422002602194501333371392267670221449 : Int) * (261843593854392016489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082F00AtanP5 * (q11EdgeS003G038082F00AtanDown ^ 2)) = N3.frac (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082F00AtanP5 * (q11EdgeS003G038082F00AtanDown ^ 2)) = q11EdgeS003G038082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082F00AtanDown ^ 2) 5 q11EdgeS003G038082F00AtanP5 q11EdgeS003G038082F00AtanP6 q11EdgeS003G038082F00AtanP5_exact hBridge19
def q11EdgeS003G038082F00AtanSeries : QI := ⟨((-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727 : Rat) / (4095 * 2 ^ 494)), ((-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057 : Rat) / (4095 * 2 ^ 494))⟩
def q11EdgeS003G038082F00AtanShifted : QI := ⟨((3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881 : Rat) / (390529632568359375 * 2 ^ 494)), ((3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G038082F00AtanPositive : QI := ⟨((27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Rat) / (390529632568359375 * 2 ^ 494)), ((27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Rat) / (390529632568359375 * 2 ^ 494))⟩
def q11EdgeS003G038082F00AtanValue : QI := ⟨((761201825627 : Rat) / 549755813888), ((190300456407 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c23bafa512fbe860 : q11EdgeS003G038082F00AtanSeries.lo = N3.frac (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b259adc5725c64f0 : q11EdgeS003G038082F00AtanSeries.hi = N3.frac (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057) (((4095 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanSeries_exact : atser q11EdgeS003G038082F00AtanRatio = q11EdgeS003G038082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082F00AtanRatio q11EdgeS003G038082F00AtanDown q11EdgeS003G038082F00AtanUp q11EdgeS003G038082F00AtanH0 q11EdgeS003G038082F00AtanP6 q11EdgeS003G038082F00AtanSeries
    q11EdgeS003G038082F00AtanDown_exact q11EdgeS003G038082F00AtanUp_exact q11EdgeS003G038082F00AtanH0_exact q11EdgeS003G038082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00AtanDown = N3.frac (-16181581933) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G038082F00AtanUp = N3.frac (-64726327731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082F00AtanH0 = N3.frac (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503) (((315 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e0255a64b143d59e
  have hBridge7 : q11EdgeS003G038082F00AtanP6 = N3.frac (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_30abf45cec78a28c
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-16181581933 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16181581932 rfl
  have hBridge11 : q11EdgeS003G038082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (-16181581933 : Int) * (774832769109912585745357291149587808790134706874815242873335430859421873827612968263766041843490009584005179697350503 : Int) * (((315 * 2 ^ 418 : Nat) : Int) : Int) = (-12538019937725321988706386881095990887115502361401761226792171615443591656353907563773458961233539952750535061569065307313262299 : Int) * 274877906944 * ((315 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) = N3.frac (-12538019937725321988706386881095990887115502361401761226792171615443591656353907563773458961233539952750535061569065307313262299) (((315 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G038082F00AtanDown) = N3.frac (16181581933) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-16181581933) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (16181581933 : Int) * (322293627593459010121546158441764170596428239695083956815887544949787216667155448703095821445586171591632009202868289472561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) = N3.frac (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat)) = N3.frac (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt33 : ((-12538019937725321988706386881095990887115502361401761226792171615443591656353907563773458961233539952750535061569065307313262299 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) - (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat))) = N3.frac (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((315 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt38 : ((-12538019937725321988706386881095990887115502361401761226792171615443591656353907563773458961233539952750535061569065307313262299 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (5215220741387346587158875451466806535569893037780963984530118104719202217415599083236523625471691136821790374101623244707807176840413 : Int) * ((315 * 2 ^ 418 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12315498024016805074525500264509114708956346121928252438279218306233332522001400880863754562567003818513877827389997354655756089580240993539520386667537 : Int) * ((315 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) + (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat))) = N3.frac (-12315498024016805074525500264509114708956346121928252438279218306233332522001400880863754562567003818513877827389997354655756089580240993539520386667537) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-64726327731 : Int) * 274877906944 - (-16181581933 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS003G038082F00AtanUp - q11EdgeS003G038082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt48 : ((-12315498024016805074525500264509114708956346121928252438279218306233332522001400880863754562567003818513877827389997354655756089580240993539520386667537 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 494 : Nat) : Int)) * (((4095 * 2 ^ 494 : Nat) : Int) : Int) = (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) + (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F00AtanUp - q11EdgeS003G038082F00AtanDown)) = N3.frac (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057) (((4095 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G038082F00AtanSeries.lo = N3.frac (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c23bafa512fbe860
  have hBridge53 : q11EdgeS003G038082F00AtanSeries.hi = N3.frac (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b259adc5725c64f0
  have hInt54 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt56 : (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) - (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat))) = q11EdgeS003G038082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt60 : (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) = (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G038082F00AtanDown * q11EdgeS003G038082F00AtanH0) + (((-q11EdgeS003G038082F00AtanDown) * q11EdgeS003G038082F00AtanP6) / (13 : Rat))) + (q11EdgeS003G038082F00AtanUp - q11EdgeS003G038082F00AtanDown)) = q11EdgeS003G038082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_dc980be0a8c1f50f : q11EdgeS003G038082F00AtanShifted.lo = N3.frac (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5a9f15cdbe20d2a : q11EdgeS003G038082F00AtanShifted.hi = N3.frac (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanShifted_exact : atanS q11EdgeS003G038082F00AtanReduced = q11EdgeS003G038082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082F00AtanReduced q11EdgeS003G038082F00AtanRatio q11EdgeS003G038082F00AtanIndex q11EdgeS003G038082F00AtanSeries q11EdgeS003G038082F00AtanShifted
    q11EdgeS003G038082F00AtanIndex_exact q11EdgeS003G038082F00AtanRatio_exact q11EdgeS003G038082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082F00AtanSeries.lo = N3.frac (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c23bafa512fbe860
  have hBridge9 : q11EdgeS003G038082F00AtanSeries.hi = N3.frac (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057) (((4095 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b259adc5725c64f0
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-12315498024016808360114567338537464619047880546016369847311832108240642775975806853961151534394426257523761874555413552383691773602885159458041796127727 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082F00AtanSeries.lo) = N3.frac (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((4095 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 494 : Nat) : Int) + (-12315498023826315181662107610633947925385057893564850110470285988994759570600138936234995234821675667942814672127832712993185849667420245144693057623057 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082F00AtanSeries.hi) = N3.frac (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082F00AtanShifted.lo = N3.frac (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc980be0a8c1f50f
  have hBridge21 : q11EdgeS003G038082F00AtanShifted.hi = N3.frac (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5a9f15cdbe20d2a
  have hInt22 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082F00AtanSeries.lo) = q11EdgeS003G038082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082F00AtanSeries.hi) = q11EdgeS003G038082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_53ba92d5a6c8571a : q11EdgeS003G038082F00AtanPositive.lo = N3.frac (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_522c1a7873957e33 : q11EdgeS003G038082F00AtanPositive.hi = N3.frac (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082F00AtanPositive_exact : atanP q11EdgeS003G038082F00AtanMagnitude = q11EdgeS003G038082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082F00AtanMagnitude q11EdgeS003G038082F00AtanReduced q11EdgeS003G038082F00AtanShifted q11EdgeS003G038082F00AtanPositive
    q11EdgeS003G038082F00AtanReduced_exact q11EdgeS003G038082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00AtanMagnitude = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (1 : Int) * 2756333458850000000000 < (14633354340035633432781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11877020881185633432780 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082F00AtanShifted.lo = N3.frac (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dc980be0a8c1f50f
  have hBridge24 : q11EdgeS003G038082F00AtanShifted.hi = N3.frac (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a5a9f15cdbe20d2a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt32 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt33 : ((157079632679489661923 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3718783077238808147498427398786732438832780150802136683194526149199201597089095252325933701495107709869509999805686049929494895396693637418460737372909024459422593727 : Int) * 100000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Int) * 100000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F00AtanShifted.hi) = N3.frac (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt42 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt43 : ((314159265358979323847 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) - (3718783077220641302284408440479683059618391015301474207050520418467670773128327710441777624936860020953669309950595776358393854146949830851239142628867937176069442881 : Int) * 200000000000000000000) * (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) = (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Int) * 200000000000000000000 * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F00AtanShifted.lo) = N3.frac (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082F00AtanPositive.lo = N3.frac (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53ba92d5a6c8571a
  have hBridge46 : q11EdgeS003G038082F00AtanPositive.hi = N3.frac (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522c1a7873957e33
  have hInt47 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt48 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt49 : (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082F00AtanShifted.hi) = q11EdgeS003G038082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt52 : (((390529632568359375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt53 : (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) = (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082F00AtanShifted.lo) = q11EdgeS003G038082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082F00AtanValue_exact : atanI q11EdgeS003G038082F00AtanArgument = q11EdgeS003G038082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082F00AtanArgument q11EdgeS003G038082F00AtanMagnitude q11EdgeS003G038082F00AtanPositive q11EdgeS003G038082F00AtanValue
    q11EdgeS003G038082F00AtanMagnitude_exact q11EdgeS003G038082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00AtanArgument = N3.frac (14633354340035633432781) (2756333458850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2756333458850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2756333458849999999999 rfl
  have hInt7 : (0 : Int) * 2756333458850000000000 ≤ (14633354340035633432781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14633354340035633432781 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082F00AtanPositive.lo = N3.frac (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_53ba92d5a6c8571a
  have hBridge10 : q11EdgeS003G038082F00AtanPositive.hi = N3.frac (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399) (((390529632568359375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_522c1a7873957e33
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (1522403651254 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) ≤ (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2423211022068861567830863115068078333991213101612797165040156265418015316212577900912528291346770308740819980146471295527387406759407204863504113610695045743418277888 rfl
  have hInt13 : (27656794397567306788881753897336152388652944880763299980606198821380781770322428334468266496315216167203199292364791262345770147303494218279170789675189669929396309313 : Int) * 1099511627776 < ((1522403651254 : Int)+1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17551101967843619975149825409936634200447082826845104183035230843434949168892016184075992789973541600477135149450653893155205500126038933150961934389304954256581722111 rfl
  have hBridge14 : (rdn q11EdgeS003G038082F00AtanPositive.lo) = N3.frac (1522403651254) 1099511627776 := root129_rdn_cert (1522403651254 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((1522403651256 : Int)-1) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) < (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2423555694786946914187784991197928990681624828669410669314274421543042594583936982826949068079878475574880176917165362466449358066499769798102428616503265247178522623 rfl
  have hInt17 : (27656794397585473634195644420592764175582237458888986019422396031754602101023572811896687395298986826543982587626483095462960964201223650789805348953657987902821790399 : Int) * 1099511627776 ≤ (1522403651256 : Int) * ((390529632568359375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17550757295125534628792903533806783543756671099788490678761112687309921890520657102161572013240433433643074952679959826216143548818946368216363619383496734752821477376 rfl
  have hBridge18 : (rup q11EdgeS003G038082F00AtanPositive.hi) = N3.frac (1522403651256) 1099511627776 := root129_rup_cert (1522403651256 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082F00AtanValue.lo = N3.frac (761201825627) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G038082F00AtanValue.hi = N3.frac (190300456407) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1522403651254 : Int) * 549755813888 = (761201825627 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082F00AtanPositive.lo) = q11EdgeS003G038082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1522403651256 : Int) * 137438953472 = (190300456407 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082F00AtanPositive.hi) = q11EdgeS003G038082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082F00 : EV := ⟨⟨((899630562613 : Rat) / 1099511627776), ((449815281309 : Rat) / 549755813888)⟩, ⟨((142244482793 : Rat) / 137438953472), ((1137955862345 : Rat) / 1099511627776)⟩, ⟨((761201825627 : Rat) / 549755813888), ((190300456407 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS003G038082F00AtU_exact : edge q11EdgeS003G038082F00U q11EdgeS003G038082Y = q11EdgeS003G038082F00 := by
  refine q11Edge082_exact q11EdgeS003G038082F00U q11EdgeS003G038082Y q11EdgeS003G038082F00LogArgument q11EdgeS003G038082F00AtanArgument q11EdgeS003G038082F00LogValue q11EdgeS003G038082F00AtanValue q11EdgeS003G038082F00
    q11EdgeS003G038082F00LogArgument_exact q11EdgeS003G038082F00AtanArgument_exact q11EdgeS003G038082F00LogValue_exact q11EdgeS003G038082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082F00U = N3.frac (14633354340035633432781) (5289749399758814845000) := rfl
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
  have hInt18 : (0 : Int) * 5289749399758814845000 ≤ (14633354340035633432781 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14633354340035633432781 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082F00LogValue.lo = N3.frac (142244482793) (68719476736) := rfl
  have hBridge25 : q11EdgeS003G038082F00LogValue.hi = N3.frac (1137955862345) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (142244482793 : Int) * (137438953472 : Int) = (142244482793 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) = N3.frac (142244482793) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1137955862345 : Int) * (1099511627776 : Int) = (1137955862345 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) = N3.frac (1137955862345) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082F00AtanValue.lo = N3.frac (761201825627) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G038082F00AtanValue.hi = N3.frac (190300456407) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((142244482793 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (4805529321 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) - (1 : Rat)) = N3.frac (4805529321) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14633354340035633432781 : Int) * (4805529321 : Int) * (727017621631991681503817891840000 : Int) = (70321013345623840646036978071701 : Int) * 5289749399758814845000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) - (1 : Rat))) = N3.frac (70321013345623840646036978071701) (727017621631991681503817891840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (761201825627 : Int) * (4543860135199948009398861824 : Int) = (3278321970177192937420234375 : Int) * 1057949879951762969 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.lo) = N3.frac (3278321970177192937420234375) (4543860135199948009398861824) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4543860135199948009398861824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((70321013345623840646036978071701 : Int) * 4543860135199948009398861824 + (3278321970177192937420234375 : Int) * 727017621631991681503817891840000) * (727017621631991681503817891840000 : Int) = (594852528573974710633274478071701 : Int) * 727017621631991681503817891840000 * 4543860135199948009398861824 := rfl
  have hBridge57 : ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.lo)) = N3.frac (594852528573974710633274478071701) (727017621631991681503817891840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1137955862345 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (38444234569 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) - (1 : Rat)) = N3.frac (38444234569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14633354340035633432781 : Int) * (38444234569 : Int) * (5816140973055933452030543134720000 : Int) = (562568106779624079508331458006389 : Int) * 5289749399758814845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) - (1 : Rat))) = N3.frac (562568106779624079508331458006389) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1135965033799987002349715456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (190300456407 : Int) * (1135965033799987002349715456 : Int) = (819580492545374927112421875 : Int) * 1057949879951762969 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.hi) = N3.frac (819580492545374927112421875) (1135965033799987002349715456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1135965033799987002349715456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((562568106779624079508331458006389 : Int) * 1135965033799987002349715456 + (819580492545374927112421875 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (4758820228611943706323931458006389 : Int) * 5816140973055933452030543134720000 * 1135965033799987002349715456 := rfl
  have hBridge77 : ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.hi)) = N3.frac (4758820228611943706323931458006389) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (727017621631991681503817891840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (899630562613 : Int) * 727017621631991681503817891840000 ≤ (594852528573974710633274478071701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 686650447634601230098002373246976 rfl
  have hInt80 : (594852528573974710633274478071701 : Int) * 1099511627776 < ((899630562613 : Int)+1) * 727017621631991681503817891840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40367173997390451405815518593023 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.lo))) = N3.frac (899630562613) 1099511627776 := root129_rdn_cert (899630562613 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((899630562618 : Int)-1) * 5816140973055933452030543134720000 < (4758820228611943706323931458006389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4379424315155881180217330435620863 rfl
  have hInt84 : (4758820228611943706323931458006389 : Int) * 1099511627776 ≤ (899630562618 : Int) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1436716657900052271813212699099136 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.hi))) = N3.frac (899630562618) 1099511627776 := root129_rup_cert (899630562618 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082F00.g.lo = N3.frac (899630562613) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (899630562613 : Int) * 1099511627776 = (899630562613 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.lo))) = q11EdgeS003G038082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082F00.g.hi = N3.frac (449815281309) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (899630562618 : Int) * 549755813888 = (449815281309 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082F00AtanValue.hi))) = q11EdgeS003G038082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082F00.l.lo = N3.frac (142244482793) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (142244482793 : Int) * 137438953472 = (142244482793 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.lo) = q11EdgeS003G038082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082F00.l.hi = N3.frac (1137955862345) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1137955862345 : Int) * 1099511627776 = (1137955862345 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082F00LogValue.hi) = q11EdgeS003G038082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082F00.a.lo = N3.frac (761201825627) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (761201825627 : Int) * 549755813888 = (761201825627 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G038082F00AtanValue.lo = q11EdgeS003G038082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082F00.a.hi = N3.frac (190300456407) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (190300456407 : Int) * 137438953472 = (190300456407 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS003G038082F00AtanValue.hi = q11EdgeS003G038082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082F00_exact : edge (q11EdgeS003G038082X + frequencyEdge 0) q11EdgeS003G038082Y = q11EdgeS003G038082F00 := by
  rw [q11EdgeS003G038082F00U_exact]
  exact q11EdgeS003G038082F00AtU_exact

end Li2Lean.P0.Q11Data
end
