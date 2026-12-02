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
def q11EdgeS003G038082P01U : Rat := ((5002411807623335221703 : Rat) / 2644874699879407422500)
def q11EdgeS003G038082P01LogArgument : Rat := ((26923467427143365355751271493257528162220209 : Rat) / 6995362178062185485539464069748093506250000)
def q11EdgeS003G038082P01AtanArgument : Rat := ((5002411807623335221703 : Rat) / 1378166729425000000000)
theorem q11EdgeS003G038082P01U_exact : q11EdgeS003G038082X - pinnedEdge 1 = q11EdgeS003G038082P01U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (12 : Int) * 5289749399758814845000) * (2644874699879407422500 : Int) = (5002411807623335221703 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 1) = N3.frac (5002411807623335221703) (2644874699879407422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P01U = N3.frac (5002411807623335221703) (2644874699879407422500) := rfl
  have hInt9 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5002411807623335221703 : Int) * 2644874699879407422500 = (5002411807623335221703 : Int) * 2644874699879407422500 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 1) = q11EdgeS003G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P01LogArgument_exact : q11EdgeS003G038082P01U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P01LogArgument := by
  have hBridge1 : q11EdgeS003G038082P01U = N3.frac (5002411807623335221703) (2644874699879407422500) := rfl
  have hInt2 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5002411807623335221703 : Int) * (5002411807623335221703 : Int) * (6995362178062185485539464069748093506250000 : Int) = (25024123893049364194920646493257528162220209 : Int) * 2644874699879407422500 * 2644874699879407422500 := rfl
  have hBridge6 : (q11EdgeS003G038082P01U * q11EdgeS003G038082P01U) = N3.frac (25024123893049364194920646493257528162220209) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01U ^ 2) = (q11EdgeS003G038082P01U * q11EdgeS003G038082P01U) := pow_two q11EdgeS003G038082P01U
  have hBridge8 : (q11EdgeS003G038082P01U ^ 2) = N3.frac (25024123893049364194920646493257528162220209) (6995362178062185485539464069748093506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt10 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (551266691770000000 : Int) * (551266691770000000 : Int) * (1119257948489949677686314251159694961 : Int) = (303894965455040185732900000000000000 : Int) * 1057949879951762969 * 1057949879951762969 := rfl
  have hBridge14 : (q11EdgeS003G038082Y * q11EdgeS003G038082Y) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G038082Y ^ 2) = (q11EdgeS003G038082Y * q11EdgeS003G038082Y) := pow_two q11EdgeS003G038082Y
  have hBridge16 : (q11EdgeS003G038082Y ^ 2) = N3.frac (303894965455040185732900000000000000) (1119257948489949677686314251159694961) := hBridge15.trans hBridge14
  have hInt17 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1119257948489949677686314251159694961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25024123893049364194920646493257528162220209 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 6995362178062185485539464069748093506250000) * (6995362178062185485539464069748093506250000 : Int) = (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P01U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P01LogArgument = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := rfl
  have hInt23 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 = (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P01U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P01AtanArgument_exact : q11EdgeS003G038082P01U / q11EdgeS003G038082Y = q11EdgeS003G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P01U = N3.frac (5002411807623335221703) (2644874699879407422500) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5002411807623335221703 : Int) * 1057949879951762969 * (1378166729425000000000 : Int) = (5002411807623335221703 : Int) * 2644874699879407422500 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P01U / q11EdgeS003G038082Y) = N3.frac (5002411807623335221703) (1378166729425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P01AtanArgument = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hInt10 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5002411807623335221703 : Int) * 1378166729425000000000 = (5002411807623335221703 : Int) * 1378166729425000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P01U / q11EdgeS003G038082Y) = q11EdgeS003G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P01LogK : Int := 2
def q11EdgeS003G038082P01LogDown : Rat := ((1057938986669 : Rat) / 1099511627776)
def q11EdgeS003G038082P01LogUp : Rat := ((528969493335 : Rat) / 549755813888)
def q11EdgeS003G038082P01LogY : Rat := ((-41572641107 : Rat) / 2157450614445)
theorem q11EdgeS003G038082P01LogK_exact : logRed q11EdgeS003G038082P01LogArgument = q11EdgeS003G038082P01LogK := by
  have hBridge1 : q11EdgeS003G038082P01LogArgument = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := rfl
  have hInt2 : (6995362178062185485539464069748093506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2807702292984658110043580825892361555414689 : Int) * 26923467427143365355751271493257528162220209 + (-10806171189727954278954466335399525473586629 : Int) * 6995362178062185485539464069748093506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P01LogArgument.num = (26923467427143365355751271493257528162220209 : Int) ∧ q11EdgeS003G038082P01LogArgument.den = (6995362178062185485539464069748093506250000 : Nat) := N3.canonical hInt2 (2807702292984658110043580825892361555414689) (-10806171189727954278954466335399525473586629) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26923467427143365355751271493257528162220209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26923467427143365355751271493257528162220209 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26923467427143365355751271493257528162220209 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6995362178062185485539464069748093506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6995362178062185485539464069748093506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6995362178062185485539464069748093506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26923467427143365355751271493257528162220209 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P01LogArgument / pow2z (2 : Int)) = N3.frac (26923467427143365355751271493257528162220209) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (26923467427143365355751271493257528162220209 : Int) * 3 ≤ (4 : Int) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31155392567564871701377610636196911613339373 rfl
  have hBridge42 : (q11EdgeS003G038082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (27981448712248741942157856278992374025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27981448712248741942157856278992374024999999 rfl
  have hInt45 : (2 : Int) * 27981448712248741942157856278992374025000000 ≤ (26923467427143365355751271493257528162220209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24807504856932612182938101921787836436660627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26923467427143365355751271493257528162220209 : Int) - (Nat.log2 6995362178062185485539464069748093506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G038082P01LogDown_exact : rdn (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK) = q11EdgeS003G038082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogArgument = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := rfl
  have hInt10 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26923467427143365355751271493257528162220209 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK) = N3.frac (26923467427143365355751271493257528162220209) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27981448712248741942157856278992374025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1057938986669 : Int) * 27981448712248741942157856278992374025000000 ≤ (26923467427143365355751271493257528162220209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25487309464204359898759870021766911027925184 rfl
  have hInt18 : (26923467427143365355751271493257528162220209 : Int) * 1099511627776 < ((1057938986669 : Int)+1) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494139248044382043397986257225462997074815 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK)) = N3.frac (1057938986669) 1099511627776 := root129_rdn_cert (1057938986669 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P01LogDown = N3.frac (1057938986669) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057938986669 : Int) * 1099511627776 = (1057938986669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK)) = q11EdgeS003G038082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P01LogUp_exact : rup (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK) = q11EdgeS003G038082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogArgument = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := rfl
  have hInt10 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (27981448712248741942157856278992374025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26923467427143365355751271493257528162220209 : Int) * 1 * (27981448712248741942157856278992374025000000 : Int) = (26923467427143365355751271493257528162220209 : Int) * 6995362178062185485539464069748093506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK) = N3.frac (26923467427143365355751271493257528162220209) (27981448712248741942157856278992374025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (27981448712248741942157856278992374025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1057938986670 : Int)-1) * 27981448712248741942157856278992374025000000 < (26923467427143365355751271493257528162220209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25487309464204359898759870021766911027925183 rfl
  have hInt18 : (26923467427143365355751271493257528162220209 : Int) * 1099511627776 ≤ (1057938986670 : Int) * 27981448712248741942157856278992374025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2494139248044382043397986257225462997074816 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK)) = N3.frac (1057938986670) 1099511627776 := root129_rup_cert (1057938986670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P01LogUp = N3.frac (528969493335) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1057938986670 : Int) * 549755813888 = (528969493335 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P01LogArgument / pow2z q11EdgeS003G038082P01LogK)) = q11EdgeS003G038082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P01LogY_exact : logCoordinate q11EdgeS003G038082P01LogDown = q11EdgeS003G038082P01LogY := by
  have hBridge1 : q11EdgeS003G038082P01LogDown = N3.frac (1057938986669) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1057938986669 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-41572641107 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P01LogDown - (1 : Rat)) = N3.frac (-41572641107) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1057938986669 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2157450614445 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P01LogDown + (1 : Rat)) = N3.frac (2157450614445) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-41572641107 : Int) * 1099511627776 * (2157450614445 : Int) = (-41572641107 : Int) * 1099511627776 * (2157450614445 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P01LogDown - (1 : Rat)) / (q11EdgeS003G038082P01LogDown + (1 : Rat))) = N3.frac (-41572641107) (2157450614445) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P01LogDown = ((q11EdgeS003G038082P01LogDown - (1 : Rat)) / (q11EdgeS003G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P01LogDown = N3.frac (-41572641107) (2157450614445) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt23 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-41572641107 : Int) * 2157450614445 = (-41572641107 : Int) * 2157450614445 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P01LogDown = q11EdgeS003G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P01LogH0 : Rat := ((8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908 : Rat) / 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625)
def q11EdgeS003G038082P01LogH1 : Rat := ((573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867 : Rat) / 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625)
def q11EdgeS003G038082P01LogH2 : Rat := ((73971053951586938836079008834527577711644933181295132756225819752163072608 : Rat) / 369757174611103545873218040064060957125087794128555046232452869135707140625)
def q11EdgeS003G038082P01LogH3 : Rat := ((11351736068633228832597483193532478254769191550667 : Rat) / 79439203899418922049839616958385330811392688635625)
def q11EdgeS003G038082P01LogH4 : Rat := ((1896891824142877455737308 : Rat) / 17066841563820062823079425)
def q11EdgeS003G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P01LogP1 : Rat := ((1728284488611426185449 : Rat) / 4654593153769108042658025)
def q11EdgeS003G038082P01LogP2 : Rat := ((2986967273574858928110878010476714939331601 : Rat) / 21665237427114251468138077352286908403107096900625)
def q11EdgeS003G038082P01LogP3 : Rat := ((5162329206909390998385213221730342972512619169897360257132073849 : Rat) / 100842865803028239783604920017471170125023943853242285336123509764283765625)
def q11EdgeS003G038082P01LogP4 : Rat := ((8921973493407226139048567452407384917162473534566918882615430431369952022084637223201 : Rat) / 469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625)
def q11EdgeS003G038082P01LogP5 : Rat := ((15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249 : Rat) / 2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625)
def q11EdgeS003G038082P01LogP6 : Rat := ((26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801 : Rat) / 10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625)
theorem q11EdgeS003G038082P01LogH6_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 6 0 = q11EdgeS003G038082P01LogH6 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P01LogH5_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 5 1 = q11EdgeS003G038082P01LogH5 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4654593153769108042658025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH6)) = q11EdgeS003G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 5 0 q11EdgeS003G038082P01LogH6 q11EdgeS003G038082P01LogH5 q11EdgeS003G038082P01LogH6_exact hBridge32
theorem q11EdgeS003G038082P01LogH4_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 4 2 = q11EdgeS003G038082P01LogH4 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH4 = N3.frac (1896891824142877455737308) (17066841563820062823079425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51200524691460188469238275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (1 : Int) * (51200524691460188469238275 : Int) = (1728284488611426185449 : Int) * 4654593153769108042658025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH5) = N3.frac (1728284488611426185449) (51200524691460188469238275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (51200524691460188469238275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17066841563820062823079425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 51200524691460188469238275 + (1728284488611426185449 : Int) * 9) * (17066841563820062823079425 : Int) = (1896891824142877455737308 : Int) * 9 * 51200524691460188469238275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH5)) = N3.frac (1896891824142877455737308) (17066841563820062823079425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17066841563820062823079425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17066841563820062823079425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1896891824142877455737308 : Int) * 17066841563820062823079425 = (1896891824142877455737308 : Int) * 17066841563820062823079425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH5)) = q11EdgeS003G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 4 1 q11EdgeS003G038082P01LogH5 q11EdgeS003G038082P01LogH4 q11EdgeS003G038082P01LogH5_exact hBridge32
theorem q11EdgeS003G038082P01LogH3_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 3 3 = q11EdgeS003G038082P01LogH3 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH3 = N3.frac (11351736068633228832597483193532478254769191550667) (79439203899418922049839616958385330811392688635625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH4 = N3.frac (1896891824142877455737308) (17066841563820062823079425) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17066841563820062823079425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (1896891824142877455737308 : Int) * (79439203899418922049839616958385330811392688635625 : Int) = (3278368716239968334680770906002424570236031292 : Int) * 4654593153769108042658025 * 17066841563820062823079425 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH4) = N3.frac (3278368716239968334680770906002424570236031292) (79439203899418922049839616958385330811392688635625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79439203899418922049839616958385330811392688635625 + (3278368716239968334680770906002424570236031292 : Int) * 7) * (79439203899418922049839616958385330811392688635625 : Int) = (11351736068633228832597483193532478254769191550667 : Int) * 7 * 79439203899418922049839616958385330811392688635625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH4)) = N3.frac (11351736068633228832597483193532478254769191550667) (79439203899418922049839616958385330811392688635625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11351736068633228832597483193532478254769191550667 : Int) * 79439203899418922049839616958385330811392688635625 = (11351736068633228832597483193532478254769191550667 : Int) * 79439203899418922049839616958385330811392688635625 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH4)) = q11EdgeS003G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 3 2 q11EdgeS003G038082P01LogH4 q11EdgeS003G038082P01LogH3 q11EdgeS003G038082P01LogH4_exact hBridge32
theorem q11EdgeS003G038082P01LogH2_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 2 4 = q11EdgeS003G038082P01LogH2 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH2 = N3.frac (73971053951586938836079008834527577711644933181295132756225819752163072608) (369757174611103545873218040064060957125087794128555046232452869135707140625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH3 = N3.frac (11351736068633228832597483193532478254769191550667) (79439203899418922049839616958385330811392688635625) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79439203899418922049839616958385330811392688635625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (11351736068633228832597483193532478254769191550667 : Int) * (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) = (19619029366229661435400821715386286627374355584123509735245925021644483 : Int) * 4654593153769108042658025 * 79439203899418922049839616958385330811392688635625 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH3) = N3.frac (19619029366229661435400821715386286627374355584123509735245925021644483) (369757174611103545873218040064060957125087794128555046232452869135707140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 369757174611103545873218040064060957125087794128555046232452869135707140625 + (19619029366229661435400821715386286627374355584123509735245925021644483 : Int) * 5) * (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) = (73971053951586938836079008834527577711644933181295132756225819752163072608 : Int) * 5 * 369757174611103545873218040064060957125087794128555046232452869135707140625 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH3)) = N3.frac (73971053951586938836079008834527577711644933181295132756225819752163072608) (369757174611103545873218040064060957125087794128555046232452869135707140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73971053951586938836079008834527577711644933181295132756225819752163072608 : Int) * 369757174611103545873218040064060957125087794128555046232452869135707140625 = (73971053951586938836079008834527577711644933181295132756225819752163072608 : Int) * 369757174611103545873218040064060957125087794128555046232452869135707140625 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH3)) = q11EdgeS003G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 2 3 q11EdgeS003G038082P01LogH3 q11EdgeS003G038082P01LogH2 q11EdgeS003G038082P01LogH3_exact hBridge32
theorem q11EdgeS003G038082P01LogH1_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 1 5 = q11EdgeS003G038082P01LogH1 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH1 = N3.frac (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867) (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH2 = N3.frac (73971053951586938836079008834527577711644933181295132756225819752163072608) (369757174611103545873218040064060957125087794128555046232452869135707140625) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (369757174611103545873218040064060957125087794128555046232452869135707140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (73971053951586938836079008834527577711644933181295132756225819752163072608 : Int) * (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) = (127843025150766648725061105643763635634926443065253843654633541081356645411932210755308660080992 : Int) * 4654593153769108042658025 * 369757174611103545873218040064060957125087794128555046232452869135707140625 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH2) = N3.frac (127843025150766648725061105643763635634926443065253843654633541081356645411932210755308660080992) (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 + (127843025150766648725061105643763635634926443065253843654633541081356645411932210755308660080992 : Int) * 3) * (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) = (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867 : Int) * 3 * 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH2)) = N3.frac (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867) (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867 : Int) * 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 = (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867 : Int) * 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH2)) = q11EdgeS003G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 1 4 q11EdgeS003G038082P01LogH2 q11EdgeS003G038082P01LogH1 q11EdgeS003G038082P01LogH2_exact hBridge32
theorem q11EdgeS003G038082P01LogH0_exact : hsum (q11EdgeS003G038082P01LogY ^ 2) 0 6 = q11EdgeS003G038082P01LogH0 := by
  have hBridge1 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt2 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge6 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge8 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P01LogH0 = N3.frac (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908) (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P01LogH1 = N3.frac (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867) (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625) := rfl
  have hInt19 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1728284488611426185449 : Int) * (573817580859101173055194901041489473707312256173372538413561811775338430612641562560600674480002867 : Int) * (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) = (991720024291317365622150261862600341300664570710870509875754080888307471161265256478069304380069384527071810600393682283 : Int) * 4654593153769108042658025 * 1721069213501851219219409519807537130215031989190921853709721534702771221901688891049536097459765625 := rfl
  have hBridge23 : ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH1) = N3.frac (991720024291317365622150261862600341300664570710870509875754080888307471161265256478069304380069384527071810600393682283) (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 + (991720024291317365622150261862600341300664570710870509875754080888307471161265256478069304380069384527071810600393682283 : Int) * 1) * (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) = (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908 : Int) * 1 * 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH1)) = N3.frac (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908) (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908 : Int) * 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 = (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908 : Int) * 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P01LogY ^ 2) * q11EdgeS003G038082P01LogH1)) = q11EdgeS003G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 0 5 q11EdgeS003G038082P01LogH1 q11EdgeS003G038082P01LogH0 q11EdgeS003G038082P01LogH1_exact hBridge32
theorem q11EdgeS003G038082P01LogP0_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P01LogP0 := by
  have hBridge1 : q11EdgeS003G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P01LogP1_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P01LogP1 := by
  have hBridge1 : q11EdgeS003G038082P01LogP1 = N3.frac (1728284488611426185449) (4654593153769108042658025) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1728284488611426185449 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 1 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP0 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1728284488611426185449 : Int) * 4654593153769108042658025 = (1728284488611426185449 : Int) * 4654593153769108042658025 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP0 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 0 q11EdgeS003G038082P01LogP0 q11EdgeS003G038082P01LogP1 q11EdgeS003G038082P01LogP0_exact hBridge19
theorem q11EdgeS003G038082P01LogP2_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P01LogP2 := by
  have hBridge1 : q11EdgeS003G038082P01LogP2 = N3.frac (2986967273574858928110878010476714939331601) (21665237427114251468138077352286908403107096900625) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP1 = N3.frac (1728284488611426185449) (4654593153769108042658025) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21665237427114251468138077352286908403107096900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1728284488611426185449 : Int) * (1728284488611426185449 : Int) * (21665237427114251468138077352286908403107096900625 : Int) = (2986967273574858928110878010476714939331601 : Int) * 4654593153769108042658025 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP1 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (2986967273574858928110878010476714939331601) (21665237427114251468138077352286908403107096900625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21665237427114251468138077352286908403107096900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21665237427114251468138077352286908403107096900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2986967273574858928110878010476714939331601 : Int) * 21665237427114251468138077352286908403107096900625 = (2986967273574858928110878010476714939331601 : Int) * 21665237427114251468138077352286908403107096900625 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP1 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 1 q11EdgeS003G038082P01LogP1 q11EdgeS003G038082P01LogP2 q11EdgeS003G038082P01LogP1_exact hBridge19
theorem q11EdgeS003G038082P01LogP3_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P01LogP3 := by
  have hBridge1 : q11EdgeS003G038082P01LogP3 = N3.frac (5162329206909390998385213221730342972512619169897360257132073849) (100842865803028239783604920017471170125023943853242285336123509764283765625) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP2 = N3.frac (2986967273574858928110878010476714939331601) (21665237427114251468138077352286908403107096900625) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (21665237427114251468138077352286908403107096900625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (100842865803028239783604920017471170125023943853242285336123509764283765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2986967273574858928110878010476714939331601 : Int) * (1728284488611426185449 : Int) * (100842865803028239783604920017471170125023943853242285336123509764283765625 : Int) = (5162329206909390998385213221730342972512619169897360257132073849 : Int) * 21665237427114251468138077352286908403107096900625 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP2 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (5162329206909390998385213221730342972512619169897360257132073849) (100842865803028239783604920017471170125023943853242285336123509764283765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (100842865803028239783604920017471170125023943853242285336123509764283765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (100842865803028239783604920017471170125023943853242285336123509764283765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5162329206909390998385213221730342972512619169897360257132073849 : Int) * 100842865803028239783604920017471170125023943853242285336123509764283765625 = (5162329206909390998385213221730342972512619169897360257132073849 : Int) * 100842865803028239783604920017471170125023943853242285336123509764283765625 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP2 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 2 q11EdgeS003G038082P01LogP2 q11EdgeS003G038082P01LogP3 q11EdgeS003G038082P01LogP2_exact hBridge19
theorem q11EdgeS003G038082P01LogP4_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P01LogP4 := by
  have hBridge1 : q11EdgeS003G038082P01LogP4 = N3.frac (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201) (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP3 = N3.frac (5162329206909390998385213221730342972512619169897360257132073849) (100842865803028239783604920017471170125023943853242285336123509764283765625) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (100842865803028239783604920017471170125023943853242285336123509764283765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5162329206909390998385213221730342972512619169897360257132073849 : Int) * (1728284488611426185449 : Int) * (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 : Int) = (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201 : Int) * 100842865803028239783604920017471170125023943853242285336123509764283765625 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP3 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201) (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201 : Int) * 469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 = (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201 : Int) * 469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP3 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 3 q11EdgeS003G038082P01LogP3 q11EdgeS003G038082P01LogP4 q11EdgeS003G038082P01LogP3_exact hBridge19
theorem q11EdgeS003G038082P01LogP5_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P01LogP5 := by
  have hBridge1 : q11EdgeS003G038082P01LogP5 = N3.frac (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249) (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP4 = N3.frac (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201) (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8921973493407226139048567452407384917162473534566918882615430431369952022084637223201 : Int) * (1728284488611426185449 : Int) * (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 : Int) = (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249 : Int) * 469382512773232150696202596311146490058645087961160505557196782191664878700460606649873481125390625 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP4 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249) (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249 : Int) * 2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 = (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249 : Int) * 2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP4 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 4 q11EdgeS003G038082P01LogP4 q11EdgeS003G038082P01LogP5 q11EdgeS003G038082P01LogP4_exact hBridge19
theorem q11EdgeS003G038082P01LogP6_exact : (q11EdgeS003G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P01LogP6 := by
  have hBridge1 : q11EdgeS003G038082P01LogP6 = N3.frac (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801) (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625) := rfl
  have hBridge2 : q11EdgeS003G038082P01LogP5 = N3.frac (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249) (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625) := rfl
  have hBridge3 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hInt4 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge8 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge10 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge9.trans hBridge8
  have hInt11 : (2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15419708396458007422976839234787951272550491197360645748988208740602398698152874288147035948494783031402249 : Int) * (1728284488611426185449 : Int) * (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 : Int) = (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801 : Int) * 2184784630453227275966934785291696911853003008062919576996112454745424055899145733837876417048004900882246762496441416015625 * 4654593153769108042658025 := rfl
  have hBridge15 : (q11EdgeS003G038082P01LogP5 * (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801) (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801 : Int) * 10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 = (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801 : Int) * 10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 := rfl
  have hBridge19 : (q11EdgeS003G038082P01LogP5 * (q11EdgeS003G038082P01LogY ^ 2)) = q11EdgeS003G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01LogY ^ 2) 5 q11EdgeS003G038082P01LogP5 q11EdgeS003G038082P01LogP6 q11EdgeS003G038082P01LogP5_exact hBridge19
def q11EdgeS003G038082P01LogPositive : QI := ⟨((740933902771 : Rat) / 549755813888), ((185233475693 : Rat) / 137438953472)⟩
theorem q11EdgeS003G038082P01LogPositive_exact : logPos q11EdgeS003G038082P01LogArgument q11EdgeS003G038082P01LogK = q11EdgeS003G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P01LogArgument q11EdgeS003G038082P01LogK q11EdgeS003G038082P01LogDown q11EdgeS003G038082P01LogUp q11EdgeS003G038082P01LogY q11EdgeS003G038082P01LogH0 q11EdgeS003G038082P01LogP6 q11EdgeS003G038082P01LogPositive
    q11EdgeS003G038082P01LogDown_exact q11EdgeS003G038082P01LogUp_exact q11EdgeS003G038082P01LogY_exact q11EdgeS003G038082P01LogH0_exact q11EdgeS003G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01LogDown = N3.frac (1057938986669) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P01LogUp = N3.frac (528969493335) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P01LogY = N3.frac (-41572641107) (2157450614445) := rfl
  have hBridge7 : q11EdgeS003G038082P01LogH0 = N3.frac (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908) (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625) := rfl
  have hBridge8 : q11EdgeS003G038082P01LogP6 = N3.frac (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801) (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1057938986669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057938986668 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2157450614445 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2157450614444 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-41572641107 : Int) * 1 < (0 : Int) * 2157450614445 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41572641106 rfl
  have hBridge16 : q11EdgeS003G038082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G038082P01LogY) = N3.frac (41572641107) (2157450614445) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-41572641107) (2157450614445))
  have hInt18 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-41572641107 : Int) * (8011868698352791329244383029664751277135645027468082652828954754814109845768028955995358265147064705952765200964218919072908 : Int) * (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) = (-333074541993027836002338209187894039372780065683879757023470614279828169117789390562378925114845067595080794193924203471197481450829156 : Int) * 2157450614445 * 8010876978328500011878760879402888676794344362897371782319079000733221538296867690738880195842684636568238129153618525390625 := rfl
  have hBridge22 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0) = N3.frac (-333074541993027836002338209187894039372780065683879757023470614279828169117789390562378925114845067595080794193924203471197481450829156) (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-333074541993027836002338209187894039372780065683879757023470614279828169117789390562378925114845067595080794193924203471197481450829156 : Int) * (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) = (-666149083986055672004676418375788078745560131367759514046941228559656338235578781124757850229690135190161588387848406942394962901658312 : Int) * 1 * 17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) = N3.frac (-666149083986055672004676418375788078745560131367759514046941228559656338235578781124757850229690135190161588387848406942394962901658312) (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21939727115401798874019129980668166931155745774008465689211006866003576506392707239303312256683726080277714043505762756695330419436075359029788485373253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41572641107 : Int) * (26649642840509741858101962094095861643250191280140182763692935108344399467154891847209619981218873926522164657180681887589674801 : Int) * (21939727115401798874019129980668166931155745774008465689211006866003576506392707239303312256683726080277714043505762756695330419436075359029788485373253173828125 : Int) = (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 2157450614445 * 10169283583367562396225754215270165301387762016642347852049215932523624115003586593397088172059553732019384538624315706819470181346830647929931640625 := rfl
  have hBridge32 : ((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) = N3.frac (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707) (21939727115401798874019129980668166931155745774008465689211006866003576506392707239303312256683726080277714043505762756695330419436075359029788485373253173828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2157450614445 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-41572641107 : Int) * (-41572641107 : Int) * (4654593153769108042658025 : Int) = (1728284488611426185449 : Int) * 2157450614445 * 2157450614445 := rfl
  have hBridge37 : (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) = N3.frac (1728284488611426185449) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G038082P01LogY ^ 2) = (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogY) := pow_two q11EdgeS003G038082P01LogY
  have hBridge39 : (q11EdgeS003G038082P01LogY ^ 2) = N3.frac (1728284488611426185449) (4654593153769108042658025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4654593153769108042658025 - (1728284488611426185449 : Int) * 1) * (4654593153769108042658025 : Int) = (4652864869280496616472576 : Int) * 1 * 4654593153769108042658025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2)) = N3.frac (4652864869280496616472576) (4654593153769108042658025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (21939727115401798874019129980668166931155745774008465689211006866003576506392707239303312256683726080277714043505762756695330419436075359029788485373253173828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4654593153769108042658025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (21931580734224055799369171398119251965818878589548921036427614786548900576735664868207320695314814441723899981008112440541010230857785930186109013196800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4652864869280496616472576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 4654593153769108042658025 * (21931580734224055799369171398119251965818878589548921036427614786548900576735664868207320695314814441723899981008112440541010230857785930186109013196800000000000 : Int) = (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 21939727115401798874019129980668166931155745774008465689211006866003576506392707239303312256683726080277714043505762756695330419436075359029788485373253173828125 * (4652864869280496616472576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))) = N3.frac (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707) (21931580734224055799369171398119251965818878589548921036427614786548900576735664868207320695314814441723899981008112440541010230857785930186109013196800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (21931580734224055799369171398119251965818878589548921036427614786548900576735664868207320695314814441723899981008112440541010230857785930186109013196800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * (10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 : Int) = (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 1 * 21931580734224055799369171398119251965818878589548921036427614786548900576735664868207320695314814441723899981008112440541010230857785930186109013196800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2)))) = N3.frac (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707) (10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G038082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G038082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G038082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G038082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((528969493335 : Int) * 1099511627776 - (1057938986669 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1057938986669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1057938986669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1057938986669 : Int) = (1 : Int) * 1099511627776 * (1057938986669 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) / q11EdgeS003G038082P01LogDown) = N3.frac (1) (1057938986669) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-666149083986055672004676418375788078745560131367759514046941228559656338235578781124757850229690135190161588387848406942394962901658312 : Int) * 10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 - (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125) * (24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000 : Int) = (-929850501174630445884379427524012828356322912162681023260634892168260285200791489799583068157184721074867568940717676274602590668940052153409182096863673353869 : Int) * 17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 * 10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) = N3.frac (-929850501174630445884379427524012828356322912162681023260634892168260285200791489799583068157184721074867568940717676274602590668940052153409182096863673353869) (24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G038082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-929850501174630445884379427524012828356322912162681023260634892168260285200791489799583068157184721074867568940717676274602590668940052153409182096863673353869 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000) * (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Int) = (1587604437077922485874476696847265665736738474100511134103694209873229166008390950405375570200990424838285437234939721230421118226486805643130828006863115997872820658759 : Int) * 24124738807646461379306088537931177162400766448503813140070376265203790634409231355028052764846295885896289979108923684595111253943564523204719914516480000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogK : Rat) * L2.lo)) = N3.frac (1587604437077922485874476696847265665736738474100511134103694209873229166008390950405375570200990424838285437234939721230421118226486805643130828006863115997872820658759) (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-666149083986055672004676418375788078745560131367759514046941228559656338235578781124757850229690135190161588387848406942394962901658312 : Int) * 10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 + (1107896037438243539204088190350365419748767471098368714684393781210641880001472353143445810877068326161985839973732178566300867780814644707 : Int) * 17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125) * (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) = (-4649252505873152229397523424796422783919124620625697077068701576477137314280900785811281219425891213605182036864292878197449264865278152838587291393140444585791 : Int) * 17283071459138127299683022458112990720457891258633856812239901777178385413322885298203465314572041903722506867913551555399138739892578125 * 10965790367112027899684585699059625982909439294774460518213807393274450288367832434103660347657407220861949990504056220270505115428892965093054506598400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) = N3.frac (-4649252505873152229397523424796422783919124620625697077068701576477137314280900785811281219425891213605182036864292878197449264865278152838587291393140444585791) (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1057938986669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4649252505873152229397523424796422783919124620625697077068701576477137314280900785811281219425891213605182036864292878197449264865278152838587291393140444585791 : Int) * 1057938986669 + (1 : Int) * 120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000) * (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) = (-4649252505759134601199488085892630083568616345399403643057632096571472509459038215046524378398087425706367666746000785796567453892120930774860791143540444585791 : Int) * 120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 * 1057938986669 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) / q11EdgeS003G038082P01LogDown)) = N3.frac (-4649252505759134601199488085892630083568616345399403643057632096571472509459038215046524378398087425706367666746000785796567453892120930774860791143540444585791) (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G038082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4649252505759134601199488085892630083568616345399403643057632096571472509459038215046524378398087425706367666746000785796567453892120930774860791143540444585791 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000) * (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Int) = (1587604437079035939277442091767225613705547645006695833760623409372788414523484924981580930247200664029869916781873808676079403375350756491159502146318326617165801119161 : Int) * 120623694038232306896530442689655885812003832242519065700351881326018953172046156775140263824231479429481449895544618422975556269717822616023599572582400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) / q11EdgeS003G038082P01LogDown)) + ((q11EdgeS003G038082P01LogK : Rat) * L2.hi)) = N3.frac (1587604437079035939277442091767225613705547645006695833760623409372788414523484924981580930247200664029869916781873808676079403375350756491159502146318326617165801119161) (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1481867805542 : Int) * 1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 ≤ (1587604437077922485874476696847265665736738474100511134103694209873229166008390950405375570200990424838285437234939721230421118226486805643130828006863115997872820658759 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 898509779305275288906567481122203704045033286138829916030339632738902215036571927502336552096769302589523495728384551312356281819721747854216890244651595940628722089984 rfl
  have hInt115 : (1587604437077922485874476696847265665736738474100511134103694209873229166008390950405375570200990424838285437234939721230421118226486805643130828006863115997872820658759 : Int) * 1099511627776 < ((1481867805542 : Int)+1) * 1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 279455982786837083129862623268967055837816638104520334949659208335501624534191322254892586811741238714006288407793362974514384876741363630388574331348404059371277910015 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogK : Rat) * L2.lo))) = N3.frac (1481867805542) 1099511627776 := root129_rdn_cert (1481867805542 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1481867805544 : Int)-1) * 1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 < (1587604437079035939277442091767225613705547645006695833760623409372788414523484924981580930247200664029869916781873808676079403375350756491159502146318326617165801119161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 944798980760370750713981000640669323538303467391372564395374721050785267358923859409882086645620188553271189149073684913654689205721740165086079532397572207793653415935 rfl
  have hInt119 : (1587604437079035939277442091767225613705547645006695833760623409372788414523484924981580930247200664029869916781873808676079403375350756491159502146318326617165801119161 : Int) * 1099511627776 ≤ (1481867805544 : Int) * 1177965762092112372036430104391170759882849924243350250979998841074403839570763249757229138908510541303529784136177914286870666696463111484605464576000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233166781331741621322449103750501436344546456851977686584624120023618572211839390347347052262890352750258594987104229373215977490741371319519385043602427792206346584064 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) / q11EdgeS003G038082P01LogDown)) + ((q11EdgeS003G038082P01LogK : Rat) * L2.hi))) = N3.frac (1481867805544) 1099511627776 := root129_rup_cert (1481867805544 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G038082P01LogPositive.lo = N3.frac (740933902771) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G038082P01LogPositive.hi = N3.frac (185233475693) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1481867805542 : Int) * 549755813888 = (740933902771 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogK : Rat) * L2.lo))) = q11EdgeS003G038082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1481867805544 : Int) * 137438953472 = (185233475693 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G038082P01LogY * q11EdgeS003G038082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G038082P01LogY) * q11EdgeS003G038082P01LogP6) / ((1 : Rat) - (q11EdgeS003G038082P01LogY ^ 2))))) + ((q11EdgeS003G038082P01LogUp - q11EdgeS003G038082P01LogDown) / q11EdgeS003G038082P01LogDown)) + ((q11EdgeS003G038082P01LogK : Rat) * L2.hi))) = q11EdgeS003G038082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G038082P01LogValue : QI := ⟨((740933902771 : Rat) / 549755813888), ((185233475693 : Rat) / 137438953472)⟩
theorem q11EdgeS003G038082P01LogValue_exact : logI q11EdgeS003G038082P01LogArgument = q11EdgeS003G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P01LogArgument q11EdgeS003G038082P01LogK q11EdgeS003G038082P01LogPositive q11EdgeS003G038082P01LogValue q11EdgeS003G038082P01LogK_exact q11EdgeS003G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01LogArgument = N3.frac (26923467427143365355751271493257528162220209) (6995362178062185485539464069748093506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6995362178062185485539464069748093506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6995362178062185485539464069748093506249999 rfl
  have hInt7 : (0 : Int) * 6995362178062185485539464069748093506250000 < (26923467427143365355751271493257528162220209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26923467427143365355751271493257528162220208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P01LogPositive.lo = N3.frac (740933902771) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G038082P01LogPositive.hi = N3.frac (185233475693) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G038082P01LogValue.lo = N3.frac (740933902771) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G038082P01LogValue.hi = N3.frac (185233475693) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740933902771 : Int) * 549755813888 = (740933902771 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G038082P01LogPositive.lo = q11EdgeS003G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (185233475693 : Int) * 137438953472 = (185233475693 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G038082P01LogPositive.hi = q11EdgeS003G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P01AtanMagnitude : Rat := ((5002411807623335221703 : Rat) / 1378166729425000000000)
def q11EdgeS003G038082P01AtanReduced : Rat := ((1378166729425000000000 : Rat) / 5002411807623335221703)
def q11EdgeS003G038082P01AtanRatio : Rat := ((510255110076664778297 : Rat) / 21387813959918340886812)
def q11EdgeS003G038082P01AtanDown : Rat := ((26231359021 : Rat) / 1099511627776)
def q11EdgeS003G038082P01AtanUp : Rat := ((13115679511 : Rat) / 549755813888)
def q11EdgeS003G038082P01AtanIndex : Nat := 1
theorem q11EdgeS003G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P01AtanArgument = q11EdgeS003G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P01AtanArgument = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt5 : (0 : Int) * 1378166729425000000000 ≤ (5002411807623335221703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002411807623335221703 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P01AtanMagnitude = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hInt8 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002411807623335221703 : Int) * 1378166729425000000000 = (5002411807623335221703 : Int) * 1378166729425000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P01AtanArgument = q11EdgeS003G038082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P01AtanMagnitude = q11EdgeS003G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P01AtanMagnitude = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt5 : (1 : Int) * 1378166729425000000000 < (5002411807623335221703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3624245078198335221702 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1378166729425000000000 * (5002411807623335221703 : Int) = (1378166729425000000000 : Int) * 1 * (5002411807623335221703 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P01AtanMagnitude) = N3.frac (1378166729425000000000) (5002411807623335221703) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P01AtanReduced = N3.frac (1378166729425000000000) (5002411807623335221703) := rfl
  have hInt14 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1378166729425000000000 : Int) * 5002411807623335221703 = (1378166729425000000000 : Int) * 5002411807623335221703 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P01AtanMagnitude) = q11EdgeS003G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P01AtanIndex_exact : atIdx q11EdgeS003G038082P01AtanReduced = q11EdgeS003G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P01AtanReduced = N3.frac (1378166729425000000000) (5002411807623335221703) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5002411807623335221703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002411807623335221702 rfl
  have hInt12 : (1 : Int) * 5002411807623335221703 ≤ (1378166729425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6022922027776664778297 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5002411807623335221703 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5002411807623335221702 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1378166729425000000000 : Int) * 8 < (3 : Int) * 5002411807623335221703 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3981901587470005665108 rfl
  have hBridge25 : q11EdgeS003G038082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P01AtanIndex]
theorem q11EdgeS003G038082P01AtanRatio_exact : (q11EdgeS003G038082P01AtanReduced - (q11EdgeS003G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P01AtanReduced * ((q11EdgeS003G038082P01AtanIndex : Rat) / 4)) = q11EdgeS003G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P01AtanReduced = N3.frac (1378166729425000000000) (5002411807623335221703) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20009647230493340886812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1378166729425000000000 : Int) * 4 - (1 : Int) * 5002411807623335221703) * (20009647230493340886812 : Int) = (510255110076664778297 : Int) * 5002411807623335221703 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P01AtanReduced - ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (510255110076664778297) (20009647230493340886812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1378166729425000000000 : Int) * (1 : Int) * (5002411807623335221703 : Int) = (344541682356250000000 : Int) * 5002411807623335221703 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P01AtanReduced * ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (344541682356250000000) (5002411807623335221703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5002411807623335221703 + (344541682356250000000 : Int) * 1) * (5002411807623335221703 : Int) = (5346953489979585221703 : Int) * 1 * 5002411807623335221703 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P01AtanReduced * ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5346953489979585221703) (5002411807623335221703) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20009647230493340886812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5002411807623335221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21387813959918340886812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5346953489979585221703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (510255110076664778297 : Int) * 5002411807623335221703 * (21387813959918340886812 : Int) = (510255110076664778297 : Int) * 20009647230493340886812 * (5346953489979585221703 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P01AtanReduced - ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P01AtanReduced * ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (510255110076664778297) (21387813959918340886812) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P01AtanRatio = N3.frac (510255110076664778297) (21387813959918340886812) := rfl
  have hInt35 : (21387813959918340886812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (21387813959918340886812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (510255110076664778297 : Int) * 21387813959918340886812 = (510255110076664778297 : Int) * 21387813959918340886812 := rfl
  have hBridge38 : ((q11EdgeS003G038082P01AtanReduced - ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P01AtanReduced * ((q11EdgeS003G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P01AtanDown_exact : rdn q11EdgeS003G038082P01AtanRatio = q11EdgeS003G038082P01AtanDown := by
  have hBridge1 : q11EdgeS003G038082P01AtanRatio = N3.frac (510255110076664778297) (21387813959918340886812) := rfl
  have hInt2 : 0 < (21387813959918340886812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26231359021 : Int) * 21387813959918340886812 ≤ (510255110076664778297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4442046893791531046420 rfl
  have hInt4 : (510255110076664778297 : Int) * 1099511627776 < ((26231359021 : Int)+1) * 21387813959918340886812 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16945767066126809840391 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P01AtanRatio) = N3.frac (26231359021) 1099511627776 := root129_rdn_cert (26231359021 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26231359021 : Int) * 1099511627776 = (26231359021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P01AtanRatio) = q11EdgeS003G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P01AtanUp_exact : rup q11EdgeS003G038082P01AtanRatio = q11EdgeS003G038082P01AtanUp := by
  have hBridge1 : q11EdgeS003G038082P01AtanRatio = N3.frac (510255110076664778297) (21387813959918340886812) := rfl
  have hInt2 : 0 < (21387813959918340886812 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26231359022 : Int)-1) * 21387813959918340886812 < (510255110076664778297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4442046893791531046419 rfl
  have hInt4 : (510255110076664778297 : Int) * 1099511627776 ≤ (26231359022 : Int) * 21387813959918340886812 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16945767066126809840392 rfl
  have hBridge5 : (rup q11EdgeS003G038082P01AtanRatio) = N3.frac (26231359022) 1099511627776 := root129_rup_cert (26231359022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P01AtanUp = N3.frac (13115679511) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26231359022 : Int) * 549755813888 = (13115679511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P01AtanRatio) = q11EdgeS003G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P01AtanH0 : Rat := ((1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899 : Rat) / (495 * 2 ^ 400))
def q11EdgeS003G038082P01AtanH1 : Rat := ((352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581 : Rat) / (495 * 2 ^ 320))
def q11EdgeS003G038082P01AtanH2 : Rat := ((174846778035080784267142509718728273987976748192025942338553581879196851899 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G038082P01AtanH3 : Rat := ((144624640031925164349320562354057890051178541480495 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G038082P01AtanH4 : Rat := ((13291991257996123539061967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P01AtanP1 : Rat := ((688084196088598078441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G038082P01AtanP2 : Rat := ((473459860906892291150290456375437588990481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G038082P01AtanP3 : Rat := ((325780247772338446910039316450437691542578278593354553640320121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G038082P01AtanP4 : Rat := ((224164239889973795228645144617524770262440874877044691602735321525657340180708611361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G038082P01AtanP5 : Rat := ((154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G038082P01AtanP6 : Rat := ((106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G038082P01AtanH6_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 6 0 = q11EdgeS003G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P01AtanH5_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 5 1 = q11EdgeS003G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-688084196088598078441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH6)) = q11EdgeS003G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 5 0 q11EdgeS003G038082P01AtanH6 q11EdgeS003G038082P01AtanH5 q11EdgeS003G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8c43a2f09cabfbef : q11EdgeS003G038082P01AtanH4 = N3.frac (13291991257996123539061967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanH4_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 4 2 = q11EdgeS003G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH4 = N3.frac (13291991257996123539061967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c43a2f09cabfbef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-688084196088598078441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-688084196088598078441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH5) = N3.frac (-688084196088598078441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-688084196088598078441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291991257996123539061967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH5)) = N3.frac (13291991257996123539061967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291991257996123539061967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291991257996123539061967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH5)) = q11EdgeS003G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 4 1 q11EdgeS003G038082P01AtanH5 q11EdgeS003G038082P01AtanH4 q11EdgeS003G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_50ad4454b4a8716a : q11EdgeS003G038082P01AtanH3 = N3.frac (144624640031925164349320562354057890051178541480495) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanH3_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 3 3 = q11EdgeS003G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH3 = N3.frac (144624640031925164349320562354057890051178541480495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50ad4454b4a8716a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH4 = N3.frac (13291991257996123539061967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8c43a2f09cabfbef
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-688084196088598078441 : Int) * (13291991257996123539061967 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9146009119174936120605154979161270679825753447 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH4) = N3.frac (-9146009119174936120605154979161270679825753447) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9146009119174936120605154979161270679825753447 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144624640031925164349320562354057890051178541480495 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH4)) = N3.frac (144624640031925164349320562354057890051178541480495) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144624640031925164349320562354057890051178541480495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144624640031925164349320562354057890051178541480495 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH4)) = q11EdgeS003G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 3 2 q11EdgeS003G038082P01AtanH4 q11EdgeS003G038082P01AtanH3 q11EdgeS003G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_df7b4b2a9d9241c8 : q11EdgeS003G038082P01AtanH2 = N3.frac (174846778035080784267142509718728273987976748192025942338553581879196851899) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanH2_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 2 4 = q11EdgeS003G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH2 = N3.frac (174846778035080784267142509718728273987976748192025942338553581879196851899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df7b4b2a9d9241c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH3 = N3.frac (144624640031925164349320562354057890051178541480495) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_50ad4454b4a8716a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-688084196088598078441 : Int) * (144624640031925164349320562354057890051178541480495 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-14216275595852872320788570964131815788831519732066903097086409754501185 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH3) = N3.frac (-14216275595852872320788570964131815788831519732066903097086409754501185) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-14216275595852872320788570964131815788831519732066903097086409754501185 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174846778035080784267142509718728273987976748192025942338553581879196851899 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH3)) = N3.frac (174846778035080784267142509718728273987976748192025942338553581879196851899) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174846778035080784267142509718728273987976748192025942338553581879196851899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174846778035080784267142509718728273987976748192025942338553581879196851899 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH3)) = q11EdgeS003G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 2 3 q11EdgeS003G038082P01AtanH3 q11EdgeS003G038082P01AtanH2 q11EdgeS003G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7c4cf04456c5cf4a : q11EdgeS003G038082P01AtanH1 = N3.frac (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanH1_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 1 5 = q11EdgeS003G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH1 = N3.frac (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c4cf04456c5cf4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH2 = N3.frac (174846778035080784267142509718728273987976748192025942338553581879196851899) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_df7b4b2a9d9241c8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-688084196088598078441 : Int) * (174846778035080784267142509718728273987976748192025942338553581879196851899 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-120309304702950109793014406191505421324470186911955927972367220560285448190469087074627861809459 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH2) = N3.frac (-120309304702950109793014406191505421324470186911955927972367220560285448190469087074627861809459) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-120309304702950109793014406191505421324470186911955927972367220560285448190469087074627861809459 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH2)) = N3.frac (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH2)) = q11EdgeS003G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 1 4 q11EdgeS003G038082P01AtanH2 q11EdgeS003G038082P01AtanH1 q11EdgeS003G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d72a6b6f3f371b2c : q11EdgeS003G038082P01AtanH0 = N3.frac (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanH0_exact : hsum (-q11EdgeS003G038082P01AtanDown ^ 2) 0 6 = q11EdgeS003G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge8 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (-688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P01AtanH0 = N3.frac (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d72a6b6f3f371b2c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P01AtanH1 = N3.frac (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7c4cf04456c5cf4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-688084196088598078441 : Int) * (352317551622247213485385567111784593488121776001935751113289498070105969305615221666714116482725581 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-242424139275897127679100811117188207617560269019739966660423644239789893552011694871623998512857719341876408046915299221 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH1) = N3.frac (-242424139275897127679100811117188207617560269019739966660423644239789893552011694871623998512857719341876408046915299221) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-242424139275897127679100811117188207617560269019739966660423644239789893552011694871623998512857719341876408046915299221 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH1)) = N3.frac (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P01AtanDown ^ 2)) * q11EdgeS003G038082P01AtanH1)) = q11EdgeS003G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P01AtanDown ^ 2) 0 5 q11EdgeS003G038082P01AtanH1 q11EdgeS003G038082P01AtanH0 q11EdgeS003G038082P01AtanH1_exact hBridge33
theorem q11EdgeS003G038082P01AtanP0_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_aa6bf2a56ce635bf : q11EdgeS003G038082P01AtanP1 = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP1_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP1 = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa6bf2a56ce635bf
  have hBridge2 : q11EdgeS003G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP0 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (688084196088598078441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (688084196088598078441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP0 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 0 q11EdgeS003G038082P01AtanP0 q11EdgeS003G038082P01AtanP1 q11EdgeS003G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d5230622b8c52d90 : q11EdgeS003G038082P01AtanP2 = N3.frac (473459860906892291150290456375437588990481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP2_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP2 = N3.frac (473459860906892291150290456375437588990481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5230622b8c52d90
  have hBridge2 : q11EdgeS003G038082P01AtanP1 = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_aa6bf2a56ce635bf
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (688084196088598078441 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (473459860906892291150290456375437588990481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP1 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (473459860906892291150290456375437588990481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (473459860906892291150290456375437588990481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (473459860906892291150290456375437588990481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP1 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 1 q11EdgeS003G038082P01AtanP1 q11EdgeS003G038082P01AtanP2 q11EdgeS003G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7a0e5c4cd026b242 : q11EdgeS003G038082P01AtanP3 = N3.frac (325780247772338446910039316450437691542578278593354553640320121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP3_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP3 = N3.frac (325780247772338446910039316450437691542578278593354553640320121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a0e5c4cd026b242
  have hBridge2 : q11EdgeS003G038082P01AtanP2 = N3.frac (473459860906892291150290456375437588990481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d5230622b8c52d90
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (473459860906892291150290456375437588990481 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (325780247772338446910039316450437691542578278593354553640320121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP2 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (325780247772338446910039316450437691542578278593354553640320121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (325780247772338446910039316450437691542578278593354553640320121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (325780247772338446910039316450437691542578278593354553640320121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP2 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 2 q11EdgeS003G038082P01AtanP2 q11EdgeS003G038082P01AtanP3 q11EdgeS003G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_224b927c675cde86 : q11EdgeS003G038082P01AtanP4 = N3.frac (224164239889973795228645144617524770262440874877044691602735321525657340180708611361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP4_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP4 = N3.frac (224164239889973795228645144617524770262440874877044691602735321525657340180708611361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_224b927c675cde86
  have hBridge2 : q11EdgeS003G038082P01AtanP3 = N3.frac (325780247772338446910039316450437691542578278593354553640320121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7a0e5c4cd026b242
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (325780247772338446910039316450437691542578278593354553640320121 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (224164239889973795228645144617524770262440874877044691602735321525657340180708611361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP3 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (224164239889973795228645144617524770262440874877044691602735321525657340180708611361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (224164239889973795228645144617524770262440874877044691602735321525657340180708611361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (224164239889973795228645144617524770262440874877044691602735321525657340180708611361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP3 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 3 q11EdgeS003G038082P01AtanP3 q11EdgeS003G038082P01AtanP4 q11EdgeS003G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_be99b73e6e1fc6b9 : q11EdgeS003G038082P01AtanP5 = N3.frac (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP5_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP5 = N3.frac (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be99b73e6e1fc6b9
  have hBridge2 : q11EdgeS003G038082P01AtanP4 = N3.frac (224164239889973795228645144617524770262440874877044691602735321525657340180708611361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_224b927c675cde86
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (224164239889973795228645144617524770262440874877044691602735321525657340180708611361 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP4 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP4 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 4 q11EdgeS003G038082P01AtanP4 q11EdgeS003G038082P01AtanP5 q11EdgeS003G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1d4b17393da4c1e6 : q11EdgeS003G038082P01AtanP6 = N3.frac (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanP6_exact : (q11EdgeS003G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P01AtanP6 = N3.frac (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d4b17393da4c1e6
  have hBridge2 : q11EdgeS003G038082P01AtanP5 = N3.frac (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_be99b73e6e1fc6b9
  have hBridge3 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26231359021 : Int) * (26231359021 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (688084196088598078441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P01AtanDown ^ 2) = (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanDown) := pow_two q11EdgeS003G038082P01AtanDown
  have hBridge10 : (q11EdgeS003G038082P01AtanDown ^ 2) = N3.frac (688084196088598078441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154243870796504268260409970022555233109093586926280136266017156929665222316432924378027993420326061768201 : Int) * (688084196088598078441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P01AtanP5 * (q11EdgeS003G038082P01AtanDown ^ 2)) = N3.frac (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P01AtanP5 * (q11EdgeS003G038082P01AtanDown ^ 2)) = q11EdgeS003G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P01AtanDown ^ 2) 5 q11EdgeS003G038082P01AtanP5 q11EdgeS003G038082P01AtanP6 q11EdgeS003G038082P01AtanP5_exact hBridge19
def q11EdgeS003G038082P01AtanSeries : QI := ⟨((526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957 : Rat) / (6435 * 2 ^ 520)), ((526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS003G038082P01AtanShifted : QI := ⟨((566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557 : Rat) / (613689422607421875 * 2 ^ 520)), ((566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G038082P01AtanPositive : QI := ⟨((2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Rat) / (613689422607421875 * 2 ^ 520)), ((2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS003G038082P01AtanValue : QI := ⟨((1431525553493 : Rat) / 1099511627776), ((1431525553495 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4cbcddb2216f72f0 : q11EdgeS003G038082P01AtanSeries.lo = N3.frac (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c7a94ac000771a5 : q11EdgeS003G038082P01AtanSeries.hi = N3.frac (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanSeries_exact : atser q11EdgeS003G038082P01AtanRatio = q11EdgeS003G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P01AtanRatio q11EdgeS003G038082P01AtanDown q11EdgeS003G038082P01AtanUp q11EdgeS003G038082P01AtanH0 q11EdgeS003G038082P01AtanP6 q11EdgeS003G038082P01AtanSeries
    q11EdgeS003G038082P01AtanDown_exact q11EdgeS003G038082P01AtanUp_exact q11EdgeS003G038082P01AtanH0_exact q11EdgeS003G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01AtanDown = N3.frac (26231359021) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G038082P01AtanUp = N3.frac (13115679511) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G038082P01AtanH0 = N3.frac (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d72a6b6f3f371b2c
  have hBridge7 : q11EdgeS003G038082P01AtanP6 = N3.frac (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_1d4b17393da4c1e6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26231359021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26231359021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (26231359021 : Int) * (1277971265513743854752000889330373689585586807181445898884515957843380783004784379646802825875155368841430193718463093921899 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (33522923084212731063832212246136320531611936246137608463527801507993422207410594223208050100328549004235232230538584413003775603100879 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) = N3.frac (33522923084212731063832212246136320531611936246137608463527801507993422207410594223208050100328549004235232230538584413003775603100879) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26231359021 : Int) * (106132769838606229600404667161281128578340048131180092758277477145391279959070292445245219875477893567566803755731683357454641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) = N3.frac (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat)) = N3.frac (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((33522923084212731063832212246136320531611936246137608463527801507993422207410594223208050100328549004235232230538584413003775603100879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) - ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat))) = N3.frac (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((33522923084212731063832212246136320531611936246137608463527801507993422207410594223208050100328549004235232230538584413003775603100879 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2784006789529640234895372191191574194050501126751405117550458672538880880129095026506691346937745540119671350718048972694083364793666461 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (526847454450980629468637095305501988381691349682958668072252351653644580682417886624573046760788254843756451404837975905241196933373583317801075669183925171347 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) + ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat))) = N3.frac (526847454450980629468637095305501988381691349682958668072252351653644580682417886624573046760788254843756451404837975905241196933373583317801075669183925171347) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((13115679511 : Int) * 1099511627776 - (26231359021 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G038082P01AtanUp - q11EdgeS003G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((526847454450980629468637095305501988381691349682958668072252351653644580682417886624573046760788254843756451404837975905241196933373583317801075669183925171347 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) + ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P01AtanUp - q11EdgeS003G038082P01AtanDown)) = N3.frac (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P01AtanSeries.lo = N3.frac (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cbcddb2216f72f0
  have hBridge52 : q11EdgeS003G038082P01AtanSeries.hi = N3.frac (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c7a94ac000771a5
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) - ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat))) = q11EdgeS003G038082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanH0) + ((q11EdgeS003G038082P01AtanDown * q11EdgeS003G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P01AtanUp - q11EdgeS003G038082P01AtanDown)) = q11EdgeS003G038082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9a79286160b459c2 : q11EdgeS003G038082P01AtanShifted.lo = N3.frac (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_990b91c9a598f78f : q11EdgeS003G038082P01AtanShifted.hi = N3.frac (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanShifted_exact : atanS q11EdgeS003G038082P01AtanReduced = q11EdgeS003G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P01AtanReduced q11EdgeS003G038082P01AtanRatio q11EdgeS003G038082P01AtanIndex q11EdgeS003G038082P01AtanSeries q11EdgeS003G038082P01AtanShifted
    q11EdgeS003G038082P01AtanIndex_exact q11EdgeS003G038082P01AtanRatio_exact q11EdgeS003G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P01AtanSeries.lo = N3.frac (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4cbcddb2216f72f0
  have hBridge9 : q11EdgeS003G038082P01AtanSeries.hi = N3.frac (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c7a94ac000771a5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((244978663126864154172 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (526847454450980629465880928583867644549144931213679009620142355538160689616042932538759554689460450767514826971369607820522722296162714834833933138038195374957 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P01AtanSeries.lo) = N3.frac (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((244978663126864154174 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (526847454471069081389920505314442566555410374860450897120301441009423255717607153763878238526262424616970022239251462207007448551705791041297295785129902453907 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P01AtanSeries.hi) = N3.frac (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P01AtanShifted.lo = N3.frac (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a79286160b459c2
  have hBridge21 : q11EdgeS003G038082P01AtanShifted.hi = N3.frac (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_990b91c9a598f78f
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P01AtanSeries.lo) = q11EdgeS003G038082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P01AtanSeries.hi) = q11EdgeS003G038082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_48864e13c7aa774e : q11EdgeS003G038082P01AtanPositive.lo = N3.frac (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d44d28d1bf2d564c : q11EdgeS003G038082P01AtanPositive.hi = N3.frac (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P01AtanPositive_exact : atanP q11EdgeS003G038082P01AtanMagnitude = q11EdgeS003G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P01AtanMagnitude q11EdgeS003G038082P01AtanReduced q11EdgeS003G038082P01AtanShifted q11EdgeS003G038082P01AtanPositive
    q11EdgeS003G038082P01AtanReduced_exact q11EdgeS003G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01AtanMagnitude = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt7 : (1 : Int) * 1378166729425000000000 < (5002411807623335221703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3624245078198335221702 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P01AtanShifted.lo = N3.frac (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9a79286160b459c2
  have hBridge24 : q11EdgeS003G038082P01AtanShifted.hi = N3.frac (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_990b91c9a598f78f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt32 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt33 : ((157079632679489661923 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (566273723801092683380103161794079265430686355287868863409005671403333180698139394915232005005698733832010255863416321247881043053914529866892876264583785749947222829662237219 : Int) * 100000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Int) * 100000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P01AtanShifted.hi) = N3.frac (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt42 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt43 : ((314159265358979323847 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) - (566273723799176899310258481992756767536191919473120037109978428587582606928472952655922460039767233345172500034984398864785909461371189610399093969369143827770488489752366557 : Int) * 200000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Int) * 200000000000000000000 * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P01AtanShifted.lo) = N3.frac (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P01AtanPositive.lo = N3.frac (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48864e13c7aa774e
  have hBridge46 : q11EdgeS003G038082P01AtanPositive.hi = N3.frac (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44d28d1bf2d564c
  have hInt47 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt48 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt49 : (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P01AtanShifted.hi) = q11EdgeS003G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt52 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt53 : (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P01AtanShifted.lo) = q11EdgeS003G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P01AtanValue_exact : atanI q11EdgeS003G038082P01AtanArgument = q11EdgeS003G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P01AtanArgument q11EdgeS003G038082P01AtanMagnitude q11EdgeS003G038082P01AtanPositive q11EdgeS003G038082P01AtanValue
    q11EdgeS003G038082P01AtanMagnitude_exact q11EdgeS003G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01AtanArgument = N3.frac (5002411807623335221703) (1378166729425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt7 : (0 : Int) * 1378166729425000000000 ≤ (5002411807623335221703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002411807623335221703 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P01AtanPositive.lo = N3.frac (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_48864e13c7aa774e
  have hBridge10 : q11EdgeS003G038082P01AtanPositive.hi = N3.frac (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d44d28d1bf2d564c
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (1431525553493 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12755461251771473064286657854725524185761834715349218532550479396771378389083527715877059768578364642464184428773847438341347303453159356711439581461769610422456737842855936 rfl
  have hInt13 : (2742493844550406878044606642186691942702089760988120644860677518121326412756817984028854558951428030666086433564848406525008844868904340905550519732361206270550622846358621661 : Int) * 1099511627776 < ((1431525553493 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2093671394929395820289200912053834530265647321913362973499947515973090719597324548351507244643140960484131396807311058256089957283824091073105467922301686389577543262157144063 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P01AtanPositive.lo) = N3.frac (1431525553493) 1099511627776 := root129_rdn_cert (1431525553493 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((1431525553495 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12755477753062250710594514806401419767304775446158882724300914320172545401698259642113097955187139281298030534404767116099608009021911588157174638716918916188161206206332927 rfl
  have hInt17 : (2742493844552322662124983456268920277063351634652412271431961806720220547486646916265013414407291571533261110915338925533736956367628105690516458550512234444876441723787309603 : Int) * 1099511627776 ≤ (1431525553495 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2093671378428105042642893055102158634684104381182553309308197081049689552584709816425271206456532185845297550701680138578331696578255338841659732865046537083811838793793667072 rfl
  have hBridge18 : (rup q11EdgeS003G038082P01AtanPositive.hi) = N3.frac (1431525553495) 1099511627776 := root129_rup_cert (1431525553495 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P01AtanValue.lo = N3.frac (1431525553493) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082P01AtanValue.hi = N3.frac (1431525553495) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1431525553493 : Int) * 1099511627776 = (1431525553493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P01AtanPositive.lo) = q11EdgeS003G038082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1431525553495 : Int) * 1099511627776 = (1431525553495 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P01AtanPositive.hi) = q11EdgeS003G038082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P01 : EV := ⟨⟨((33863124903 : Rat) / 549755813888), ((33863124905 : Rat) / 549755813888)⟩, ⟨((740933902771 : Rat) / 1099511627776), ((185233475693 : Rat) / 274877906944)⟩, ⟨((1431525553493 : Rat) / 1099511627776), ((1431525553495 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082P01AtU_exact : edge q11EdgeS003G038082P01U q11EdgeS003G038082Y = q11EdgeS003G038082P01 := by
  refine q11Edge082_exact q11EdgeS003G038082P01U q11EdgeS003G038082Y q11EdgeS003G038082P01LogArgument q11EdgeS003G038082P01AtanArgument q11EdgeS003G038082P01LogValue q11EdgeS003G038082P01AtanValue q11EdgeS003G038082P01
    q11EdgeS003G038082P01LogArgument_exact q11EdgeS003G038082P01AtanArgument_exact q11EdgeS003G038082P01LogValue_exact q11EdgeS003G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P01U = N3.frac (5002411807623335221703) (2644874699879407422500) := rfl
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
  have hInt17 : 0 < (2644874699879407422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2644874699879407422499 rfl
  have hInt18 : (0 : Int) * 2644874699879407422500 ≤ (5002411807623335221703 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5002411807623335221703 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P01LogValue.lo = N3.frac (740933902771) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G038082P01LogValue.hi = N3.frac (185233475693) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (740933902771 : Int) * (1099511627776 : Int) = (740933902771 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) = N3.frac (740933902771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (185233475693 : Int) * (274877906944 : Int) = (185233475693 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) = N3.frac (185233475693) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P01AtanValue.lo = N3.frac (1431525553493) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082P01AtanValue.hi = N3.frac (1431525553495) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((740933902771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-358577725005 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-358577725005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5002411807623335221703 : Int) * (-358577725005 : Int) * (581614097305593345203054313472000 : Int) = (-358750689103145051949749808356703 : Int) * 2644874699879407422500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (-358750689103145051949749808356703) (581614097305593345203054313472000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1431525553493 : Int) * (9087720270399896018797723648 : Int) = (6165252781705502170723515625 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.lo) = N3.frac (6165252781705502170723515625) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (581614097305593345203054313472000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-358750689103145051949749808356703 : Int) * 9087720270399896018797723648 + (6165252781705502170723515625 : Int) * 581614097305593345203054313472000) * (581614097305593345203054313472000 : Int) = (35825488926007086976555191643297 : Int) * 581614097305593345203054313472000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.lo)) = N3.frac (35825488926007086976555191643297) (581614097305593345203054313472000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((185233475693 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-89644431251 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-89644431251) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5002411807623335221703 : Int) * (-89644431251 : Int) * (727017621631991681503817891840000 : Int) = (-448438361377680711985281426640453 : Int) * 2644874699879407422500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (-448438361377680711985281426640453) (727017621631991681503817891840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1431525553495 : Int) * (9087720270399896018797723648 : Int) = (6165252781714115712782421875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.hi) = N3.frac (6165252781714115712782421875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (727017621631991681503817891840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-448438361377680711985281426640453 : Int) * 9087720270399896018797723648 + (6165252781714115712782421875 : Int) * 727017621631991681503817891840000) * (727017621631991681503817891840000 : Int) = (44781861159448545037312323359547 : Int) * 727017621631991681503817891840000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.hi)) = N3.frac (44781861159448545037312323359547) (727017621631991681503817891840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (581614097305593345203054313472000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (67726249806 : Int) * 581614097305593345203054313472000 ≤ (35825488926007086976555191643297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95307803430960884434613642985472 rfl
  have hInt80 : (35825488926007086976555191643297 : Int) * 1099511627776 < ((67726249806 : Int)+1) * 581614097305593345203054313472000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 486306293874632460768440670486527 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.lo))) = N3.frac (67726249806) 1099511627776 := root129_rdn_cert (67726249806 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (727017621631991681503817891840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((67726249810 : Int)-1) * 727017621631991681503817891840000 < (44781861159448545037312323359547 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70789548752583983160408221417471 rfl
  have hInt84 : (44781861159448545037312323359547 : Int) * 1099511627776 ≤ (67726249810 : Int) * 727017621631991681503817891840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656228072879407698343409670422528 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.hi))) = N3.frac (67726249810) 1099511627776 := root129_rup_cert (67726249810 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P01.g.lo = N3.frac (33863124903) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (67726249806 : Int) * 549755813888 = (33863124903 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.lo))) = q11EdgeS003G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P01.g.hi = N3.frac (33863124905) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (67726249810 : Int) * 549755813888 = (33863124905 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P01AtanValue.hi))) = q11EdgeS003G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P01.l.lo = N3.frac (740933902771) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (740933902771 : Int) * 1099511627776 = (740933902771 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.lo) = q11EdgeS003G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P01.l.hi = N3.frac (185233475693) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (185233475693 : Int) * 274877906944 = (185233475693 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P01LogValue.hi) = q11EdgeS003G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P01.a.lo = N3.frac (1431525553493) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1431525553493 : Int) * 1099511627776 = (1431525553493 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082P01AtanValue.lo = q11EdgeS003G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P01.a.hi = N3.frac (1431525553495) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1431525553495 : Int) * 1099511627776 = (1431525553495 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082P01AtanValue.hi = q11EdgeS003G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P01_exact : edge (q11EdgeS003G038082X - pinnedEdge 1) q11EdgeS003G038082Y = q11EdgeS003G038082P01 := by
  rw [q11EdgeS003G038082P01U_exact]
  exact q11EdgeS003G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
