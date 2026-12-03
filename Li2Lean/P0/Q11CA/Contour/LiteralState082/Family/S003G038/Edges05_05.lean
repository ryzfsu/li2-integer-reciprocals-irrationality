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
def q11EdgeS003G038082P05U : Rat := ((3679974457683631510453 : Rat) / 2644874699879407422500)
def q11EdgeS003G038082P05LogArgument : Rat := ((15441555543297939003232714040126250248265209 : Rat) / 6995362178062185485539464069748093506250000)
def q11EdgeS003G038082P05AtanArgument : Rat := ((3679974457683631510453 : Rat) / 1378166729425000000000)
theorem q11EdgeS003G038082P05U_exact : q11EdgeS003G038082X - pinnedEdge 5 = q11EdgeS003G038082P05U := by
  have hBridge1 : q11EdgeS003G038082X = N3.frac (11988479640156226010281) (5289749399758814845000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5289749399758814845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11988479640156226010281 : Int) * 32 - (28 : Int) * 5289749399758814845000) * (2644874699879407422500 : Int) = (3679974457683631510453 : Int) * 5289749399758814845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G038082X - pinnedEdge 5) = N3.frac (3679974457683631510453) (2644874699879407422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G038082P05U = N3.frac (3679974457683631510453) (2644874699879407422500) := rfl
  have hInt9 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3679974457683631510453 : Int) * 2644874699879407422500 = (3679974457683631510453 : Int) * 2644874699879407422500 := rfl
  have hBridge12 : (q11EdgeS003G038082X - pinnedEdge 5) = q11EdgeS003G038082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G038082P05LogArgument_exact : q11EdgeS003G038082P05U ^ 2 + q11EdgeS003G038082Y ^ 2 = q11EdgeS003G038082P05LogArgument := by
  have hBridge1 : q11EdgeS003G038082P05U = N3.frac (3679974457683631510453) (2644874699879407422500) := rfl
  have hInt2 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3679974457683631510453 : Int) * (3679974457683631510453 : Int) * (6995362178062185485539464069748093506250000 : Int) = (13542212009203937842402089040126250248265209 : Int) * 2644874699879407422500 * 2644874699879407422500 := rfl
  have hBridge6 : (q11EdgeS003G038082P05U * q11EdgeS003G038082P05U) = N3.frac (13542212009203937842402089040126250248265209) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05U ^ 2) = (q11EdgeS003G038082P05U * q11EdgeS003G038082P05U) := pow_two q11EdgeS003G038082P05U
  have hBridge8 : (q11EdgeS003G038082P05U ^ 2) = N3.frac (13542212009203937842402089040126250248265209) (6995362178062185485539464069748093506250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((13542212009203937842402089040126250248265209 : Int) * 1119257948489949677686314251159694961 + (303894965455040185732900000000000000 : Int) * 6995362178062185485539464069748093506250000) * (6995362178062185485539464069748093506250000 : Int) = (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 * 1119257948489949677686314251159694961 := rfl
  have hBridge21 : ((q11EdgeS003G038082P05U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G038082P05LogArgument = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := rfl
  have hInt23 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 = (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 := rfl
  have hBridge26 : ((q11EdgeS003G038082P05U ^ 2) + (q11EdgeS003G038082Y ^ 2)) = q11EdgeS003G038082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G038082P05AtanArgument_exact : q11EdgeS003G038082P05U / q11EdgeS003G038082Y = q11EdgeS003G038082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G038082P05U = N3.frac (3679974457683631510453) (2644874699879407422500) := rfl
  have hBridge2 : q11EdgeS003G038082Y = N3.frac (551266691770000000) (1057949879951762969) := rfl
  have hInt3 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (551266691770000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3679974457683631510453 : Int) * 1057949879951762969 * (1378166729425000000000 : Int) = (3679974457683631510453 : Int) * 2644874699879407422500 * (551266691770000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G038082P05U / q11EdgeS003G038082Y) = N3.frac (3679974457683631510453) (1378166729425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G038082P05AtanArgument = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hInt10 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679974457683631510453 : Int) * 1378166729425000000000 = (3679974457683631510453 : Int) * 1378166729425000000000 := rfl
  have hBridge13 : (q11EdgeS003G038082P05U / q11EdgeS003G038082Y) = q11EdgeS003G038082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G038082P05LogK : Int := 1
def q11EdgeS003G038082P05LogDown : Rat := ((606765219535 : Rat) / 549755813888)
def q11EdgeS003G038082P05LogUp : Rat := ((1213530439071 : Rat) / 1099511627776)
def q11EdgeS003G038082P05LogY : Rat := ((57009405647 : Rat) / 1156521033423)
theorem q11EdgeS003G038082P05LogK_exact : logRed q11EdgeS003G038082P05LogArgument = q11EdgeS003G038082P05LogK := by
  have hBridge1 : q11EdgeS003G038082P05LogArgument = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := rfl
  have hInt2 : (6995362178062185485539464069748093506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1152313870062569600110658775650926259469689 : Int) * 15441555543297939003232714040126250248265209 + (-2543616495466833652265104281838895195413131 : Int) * 6995362178062185485539464069748093506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G038082P05LogArgument.num = (15441555543297939003232714040126250248265209 : Int) ∧ q11EdgeS003G038082P05LogArgument.den = (6995362178062185485539464069748093506250000 : Nat) := N3.canonical hInt2 (1152313870062569600110658775650926259469689) (-2543616495466833652265104281838895195413131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 15441555543297939003232714040126250248265209 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (15441555543297939003232714040126250248265209 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 15441555543297939003232714040126250248265209 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6995362178062185485539464069748093506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6995362178062185485539464069748093506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6995362178062185485539464069748093506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13990724356124370971078928139496187012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15441555543297939003232714040126250248265209 : Int) * 1 * (13990724356124370971078928139496187012500000 : Int) = (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G038082P05LogArgument / pow2z (1 : Int)) = N3.frac (15441555543297939003232714040126250248265209) (13990724356124370971078928139496187012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13990724356124370971078928139496187012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13990724356124370971078928139496187012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (15441555543297939003232714040126250248265209 : Int) * 3 ≤ (4 : Int) * 13990724356124370971078928139496187012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9638230794603666874617570437605997305204373 rfl
  have hBridge42 : (q11EdgeS003G038082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13990724356124370971078928139496187012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13990724356124370971078928139496187012499999 rfl
  have hInt45 : (2 : Int) * 13990724356124370971078928139496187012500000 ≤ (15441555543297939003232714040126250248265209 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18343217917645075067540285841386376719795627 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G038082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G038082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G038082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 15441555543297939003232714040126250248265209 : Int) - (Nat.log2 6995362178062185485539464069748093506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G038082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G038082P05LogDown_exact : rdn (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK) = q11EdgeS003G038082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogArgument = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := rfl
  have hInt10 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13990724356124370971078928139496187012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15441555543297939003232714040126250248265209 : Int) * 1 * (13990724356124370971078928139496187012500000 : Int) = (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK) = N3.frac (15441555543297939003232714040126250248265209) (13990724356124370971078928139496187012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13990724356124370971078928139496187012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1213530439070 : Int) * 13990724356124370971078928139496187012500000 ≤ (15441555543297939003232714040126250248265209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10082012729386403645756757147247489363845184 rfl
  have hInt18 : (15441555543297939003232714040126250248265209 : Int) * 1099511627776 < ((1213530439070 : Int)+1) * 13990724356124370971078928139496187012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3908711626737967325322170992248697648654815 rfl
  have hBridge19 : (rdn (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK)) = N3.frac (1213530439070) 1099511627776 := root129_rdn_cert (1213530439070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P05LogDown = N3.frac (606765219535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1213530439070 : Int) * 549755813888 = (606765219535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK)) = q11EdgeS003G038082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P05LogUp_exact : rup (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK) = q11EdgeS003G038082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G038082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G038082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G038082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogArgument = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := rfl
  have hInt10 : (6995362178062185485539464069748093506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13990724356124370971078928139496187012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15441555543297939003232714040126250248265209 : Int) * 1 * (13990724356124370971078928139496187012500000 : Int) = (15441555543297939003232714040126250248265209 : Int) * 6995362178062185485539464069748093506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK) = N3.frac (15441555543297939003232714040126250248265209) (13990724356124370971078928139496187012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13990724356124370971078928139496187012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1213530439071 : Int)-1) * 13990724356124370971078928139496187012500000 < (15441555543297939003232714040126250248265209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10082012729386403645756757147247489363845183 rfl
  have hInt18 : (15441555543297939003232714040126250248265209 : Int) * 1099511627776 ≤ (1213530439071 : Int) * 13990724356124370971078928139496187012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3908711626737967325322170992248697648654816 rfl
  have hBridge19 : (rup (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK)) = N3.frac (1213530439071) 1099511627776 := root129_rup_cert (1213530439071 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G038082P05LogUp = N3.frac (1213530439071) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1213530439071 : Int) * 1099511627776 = (1213530439071 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G038082P05LogArgument / pow2z q11EdgeS003G038082P05LogK)) = q11EdgeS003G038082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G038082P05LogY_exact : logCoordinate q11EdgeS003G038082P05LogDown = q11EdgeS003G038082P05LogY := by
  have hBridge1 : q11EdgeS003G038082P05LogDown = N3.frac (606765219535) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((606765219535 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (57009405647 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G038082P05LogDown - (1 : Rat)) = N3.frac (57009405647) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((606765219535 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1156521033423 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G038082P05LogDown + (1 : Rat)) = N3.frac (1156521033423) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57009405647 : Int) * 549755813888 * (1156521033423 : Int) = (57009405647 : Int) * 549755813888 * (1156521033423 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G038082P05LogDown - (1 : Rat)) / (q11EdgeS003G038082P05LogDown + (1 : Rat))) = N3.frac (57009405647) (1156521033423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G038082P05LogDown = ((q11EdgeS003G038082P05LogDown - (1 : Rat)) / (q11EdgeS003G038082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G038082P05LogDown = N3.frac (57009405647) (1156521033423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt23 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57009405647 : Int) * 1156521033423 = (57009405647 : Int) * 1156521033423 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G038082P05LogDown = q11EdgeS003G038082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G038082P05LogH0 : Rat := ((235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044 : Rat) / 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695)
def q11EdgeS003G038082P05LogH1 : Rat := ((58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861 : Rat) / 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455)
def q11EdgeS003G038082P05LogH2 : Rat := ((26367469129412350578245674540688035705124585420363706893654863010636821664 : Rat) / 131608489039957941533053126284046191642757378063918628807045400682721519895)
def q11EdgeS003G038082P05LogH3 : Rat := ((2816634015615187756887830403179695593364155378193 : Rat) / 19679172272964563939845410935893764871760101541451)
def q11EdgeS003G038082P05LogH4 : Rat := ((1638022284359762274829300 : Rat) / 14712949908247842714066219)
def q11EdgeS003G038082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P05LogP1 : Rat := ((3250072332224195488609 : Rat) / 1337540900749803883096929)
def q11EdgeS003G038082P05LogP2 : Rat := ((10562970164689221333024927749488628248754881 : Rat) / 1789015661178596721804128266899433170160009231041)
def q11EdgeS003G038082P05LogP3 : Rat := ((34330417078366091890323264720305287804685377948171252541668650529 : Rat) / 2392881618908326209691875023346294393504679601162156887400825466958573089)
def q11EdgeS003G038082P05LogP4 : Rat := ((111576338700114635650744265418104751260233862557332125152070046037666999865526821324161 : Rat) / 3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681)
def q11EdgeS003G038082P05LogP5 : Rat := ((362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049 : Rat) / 4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649)
def q11EdgeS003G038082P05LogP6 : Rat := ((1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841 : Rat) / 5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921)
theorem q11EdgeS003G038082P05LogH6_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 6 0 = q11EdgeS003G038082P05LogH6 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G038082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G038082P05LogH5_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 5 1 = q11EdgeS003G038082P05LogH5 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1337540900749803883096929 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH6)) = q11EdgeS003G038082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 5 0 q11EdgeS003G038082P05LogH6 q11EdgeS003G038082P05LogH5 q11EdgeS003G038082P05LogH6_exact hBridge32
theorem q11EdgeS003G038082P05LogH4_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 4 2 = q11EdgeS003G038082P05LogH4 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH4 = N3.frac (1638022284359762274829300) (14712949908247842714066219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (1 : Int) * (14712949908247842714066219 : Int) = (3250072332224195488609 : Int) * 1337540900749803883096929 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH5) = N3.frac (3250072332224195488609) (14712949908247842714066219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14712949908247842714066219 + (3250072332224195488609 : Int) * 9) * (14712949908247842714066219 : Int) = (1638022284359762274829300 : Int) * 9 * 14712949908247842714066219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH5)) = N3.frac (1638022284359762274829300) (14712949908247842714066219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1638022284359762274829300 : Int) * 14712949908247842714066219 = (1638022284359762274829300 : Int) * 14712949908247842714066219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH5)) = q11EdgeS003G038082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 4 1 q11EdgeS003G038082P05LogH5 q11EdgeS003G038082P05LogH4 q11EdgeS003G038082P05LogH5_exact hBridge32
theorem q11EdgeS003G038082P05LogH3_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 3 3 = q11EdgeS003G038082P05LogH3 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH3 = N3.frac (2816634015615187756887830403179695593364155378193) (19679172272964563939845410935893764871760101541451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH4 = N3.frac (1638022284359762274829300) (14712949908247842714066219) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14712949908247842714066219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (1638022284359762274829300 : Int) * (19679172272964563939845410935893764871760101541451 : Int) = (5323690905964336909914555194872040255569443700 : Int) * 1337540900749803883096929 * 14712949908247842714066219 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH4) = N3.frac (5323690905964336909914555194872040255569443700) (19679172272964563939845410935893764871760101541451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19679172272964563939845410935893764871760101541451 + (5323690905964336909914555194872040255569443700 : Int) * 7) * (19679172272964563939845410935893764871760101541451 : Int) = (2816634015615187756887830403179695593364155378193 : Int) * 7 * 19679172272964563939845410935893764871760101541451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH4)) = N3.frac (2816634015615187756887830403179695593364155378193) (19679172272964563939845410935893764871760101541451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2816634015615187756887830403179695593364155378193 : Int) * 19679172272964563939845410935893764871760101541451 = (2816634015615187756887830403179695593364155378193 : Int) * 19679172272964563939845410935893764871760101541451 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH4)) = q11EdgeS003G038082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 3 2 q11EdgeS003G038082P05LogH4 q11EdgeS003G038082P05LogH3 q11EdgeS003G038082P05LogH4_exact hBridge32
theorem q11EdgeS003G038082P05LogH2_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 2 4 = q11EdgeS003G038082P05LogH2 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH2 = N3.frac (26367469129412350578245674540688035705124585420363706893654863010636821664) (131608489039957941533053126284046191642757378063918628807045400682721519895) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH3 = N3.frac (2816634015615187756887830403179695593364155378193) (19679172272964563939845410935893764871760101541451) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19679172272964563939845410935893764871760101541451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26321697807991588306610625256809238328551475612783725761409080136544303979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (2816634015615187756887830403179695593364155378193 : Int) * (26321697807991588306610625256809238328551475612783725761409080136544303979 : Int) = (9154264284152454327009856775759475314621961515996226449156574818503537 : Int) * 1337540900749803883096929 * 19679172272964563939845410935893764871760101541451 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH3) = N3.frac (9154264284152454327009856775759475314621961515996226449156574818503537) (26321697807991588306610625256809238328551475612783725761409080136544303979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26321697807991588306610625256809238328551475612783725761409080136544303979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131608489039957941533053126284046191642757378063918628807045400682721519895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26321697807991588306610625256809238328551475612783725761409080136544303979 + (9154264284152454327009856775759475314621961515996226449156574818503537 : Int) * 5) * (131608489039957941533053126284046191642757378063918628807045400682721519895 : Int) = (26367469129412350578245674540688035705124585420363706893654863010636821664 : Int) * 5 * 26321697807991588306610625256809238328551475612783725761409080136544303979 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH3)) = N3.frac (26367469129412350578245674540688035705124585420363706893654863010636821664) (131608489039957941533053126284046191642757378063918628807045400682721519895) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131608489039957941533053126284046191642757378063918628807045400682721519895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131608489039957941533053126284046191642757378063918628807045400682721519895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26367469129412350578245674540688035705124585420363706893654863010636821664 : Int) * 131608489039957941533053126284046191642757378063918628807045400682721519895 = (26367469129412350578245674540688035705124585420363706893654863010636821664 : Int) * 131608489039957941533053126284046191642757378063918628807045400682721519895 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH3)) = q11EdgeS003G038082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 2 3 q11EdgeS003G038082P05LogH3 q11EdgeS003G038082P05LogH2 q11EdgeS003G038082P05LogH3_exact hBridge32
theorem q11EdgeS003G038082P05LogH1_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 1 5 = q11EdgeS003G038082P05LogH1 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH1 = N3.frac (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861) (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH2 = N3.frac (26367469129412350578245674540688035705124585420363706893654863010636821664) (131608489039957941533053126284046191642757378063918628807045400682721519895) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131608489039957941533053126284046191642757378063918628807045400682721519895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (26367469129412350578245674540688035705124585420363706893654863010636821664 : Int) * (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) = (85696181888278675658291793714295985778343871503645517425562335553634369405063283445207276425376 : Int) * 1337540900749803883096929 * 131608489039957941533053126284046191642757378063918628807045400682721519895 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH2) = N3.frac (85696181888278675658291793714295985778343871503645517425562335553634369405063283445207276425376) (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 + (85696181888278675658291793714295985778343871503645517425562335553634369405063283445207276425376 : Int) * 3) * (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) = (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861 : Int) * 3 * 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH2)) = N3.frac (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861) (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861 : Int) * 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 = (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861 : Int) * 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH2)) = q11EdgeS003G038082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 1 4 q11EdgeS003G038082P05LogH2 q11EdgeS003G038082P05LogH1 q11EdgeS003G038082P05LogH2_exact hBridge32
theorem q11EdgeS003G038082P05LogH0_exact : hsum (q11EdgeS003G038082P05LogY ^ 2) 0 6 = q11EdgeS003G038082P05LogH0 := by
  have hBridge1 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt2 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge6 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge8 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G038082P05LogH0 = N3.frac (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044) (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G038082P05LogH1 = N3.frac (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861) (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455) := rfl
  have hInt19 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3250072332224195488609 : Int) * (58762941840830291079307406537081325672228571824817620354194719516868242412924981872681296105392861 : Int) * (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) = (190983811436982063402470616723616966579084930553569238901443535189895230740528386801243800573844944535705813231795420349 : Int) * 1337540900749803883096929 * 176031736976826037210947344230101089059350683859941924510307471543943824130559755767708266486902455 := rfl
  have hBridge23 : ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH1) = N3.frac (190983811436982063402470616723616966579084930553569238901443535189895230740528386801243800573844944535705813231795420349) (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 + (190983811436982063402470616723616966579084930553569238901443535189895230740528386801243800573844944535705813231795420349 : Int) * 1) * (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) = (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044 : Int) * 1 * 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH1)) = N3.frac (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044) (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044 : Int) * 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 = (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044 : Int) * 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G038082P05LogY ^ 2) * q11EdgeS003G038082P05LogH1)) = q11EdgeS003G038082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 0 5 q11EdgeS003G038082P05LogH1 q11EdgeS003G038082P05LogH0 q11EdgeS003G038082P05LogH1_exact hBridge32
theorem q11EdgeS003G038082P05LogP0_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P05LogP0 := by
  have hBridge1 : q11EdgeS003G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G038082P05LogP1_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P05LogP1 := by
  have hBridge1 : q11EdgeS003G038082P05LogP1 = N3.frac (3250072332224195488609) (1337540900749803883096929) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3250072332224195488609 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP0 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3250072332224195488609 : Int) * 1337540900749803883096929 = (3250072332224195488609 : Int) * 1337540900749803883096929 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP0 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 0 q11EdgeS003G038082P05LogP0 q11EdgeS003G038082P05LogP1 q11EdgeS003G038082P05LogP0_exact hBridge19
theorem q11EdgeS003G038082P05LogP2_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P05LogP2 := by
  have hBridge1 : q11EdgeS003G038082P05LogP2 = N3.frac (10562970164689221333024927749488628248754881) (1789015661178596721804128266899433170160009231041) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP1 = N3.frac (3250072332224195488609) (1337540900749803883096929) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1789015661178596721804128266899433170160009231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3250072332224195488609 : Int) * (3250072332224195488609 : Int) * (1789015661178596721804128266899433170160009231041 : Int) = (10562970164689221333024927749488628248754881 : Int) * 1337540900749803883096929 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP1 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (10562970164689221333024927749488628248754881) (1789015661178596721804128266899433170160009231041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1789015661178596721804128266899433170160009231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1789015661178596721804128266899433170160009231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10562970164689221333024927749488628248754881 : Int) * 1789015661178596721804128266899433170160009231041 = (10562970164689221333024927749488628248754881 : Int) * 1789015661178596721804128266899433170160009231041 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP1 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 1 q11EdgeS003G038082P05LogP1 q11EdgeS003G038082P05LogP2 q11EdgeS003G038082P05LogP1_exact hBridge19
theorem q11EdgeS003G038082P05LogP3_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P05LogP3 := by
  have hBridge1 : q11EdgeS003G038082P05LogP3 = N3.frac (34330417078366091890323264720305287804685377948171252541668650529) (2392881618908326209691875023346294393504679601162156887400825466958573089) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP2 = N3.frac (10562970164689221333024927749488628248754881) (1789015661178596721804128266899433170160009231041) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (1789015661178596721804128266899433170160009231041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2392881618908326209691875023346294393504679601162156887400825466958573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10562970164689221333024927749488628248754881 : Int) * (3250072332224195488609 : Int) * (2392881618908326209691875023346294393504679601162156887400825466958573089 : Int) = (34330417078366091890323264720305287804685377948171252541668650529 : Int) * 1789015661178596721804128266899433170160009231041 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP2 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (34330417078366091890323264720305287804685377948171252541668650529) (2392881618908326209691875023346294393504679601162156887400825466958573089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2392881618908326209691875023346294393504679601162156887400825466958573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2392881618908326209691875023346294393504679601162156887400825466958573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34330417078366091890323264720305287804685377948171252541668650529 : Int) * 2392881618908326209691875023346294393504679601162156887400825466958573089 = (34330417078366091890323264720305287804685377948171252541668650529 : Int) * 2392881618908326209691875023346294393504679601162156887400825466958573089 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP2 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 2 q11EdgeS003G038082P05LogP2 q11EdgeS003G038082P05LogP3 q11EdgeS003G038082P05LogP2_exact hBridge19
theorem q11EdgeS003G038082P05LogP4_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P05LogP4 := by
  have hBridge1 : q11EdgeS003G038082P05LogP4 = N3.frac (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161) (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP3 = N3.frac (34330417078366091890323264720305287804685377948171252541668650529) (2392881618908326209691875023346294393504679601162156887400825466958573089) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (2392881618908326209691875023346294393504679601162156887400825466958573089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34330417078366091890323264720305287804685377948171252541668650529 : Int) * (3250072332224195488609 : Int) * (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 : Int) = (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161 : Int) * 2392881618908326209691875023346294393504679601162156887400825466958573089 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP3 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161) (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161 : Int) * 3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 = (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161 : Int) * 3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP3 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 3 q11EdgeS003G038082P05LogP3 q11EdgeS003G038082P05LogP4 q11EdgeS003G038082P05LogP3_exact hBridge19
theorem q11EdgeS003G038082P05LogP5_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P05LogP5 := by
  have hBridge1 : q11EdgeS003G038082P05LogP5 = N3.frac (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049) (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP4 = N3.frac (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161) (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (111576338700114635650744265418104751260233862557332125152070046037666999865526821324161 : Int) * (3250072332224195488609 : Int) * (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 : Int) = (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049 : Int) * 3200577035942291585653588076910928891988194251998944082005590391708069529646541013958332117943681 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP4 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049) (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049 : Int) * 4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 = (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049 : Int) * 4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP4 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 4 q11EdgeS003G038082P05LogP4 q11EdgeS003G038082P05LogP5 q11EdgeS003G038082P05LogP4_exact hBridge19
theorem q11EdgeS003G038082P05LogP6_exact : (q11EdgeS003G038082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P05LogP6 := by
  have hBridge1 : q11EdgeS003G038082P05LogP6 = N3.frac (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841) (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921) := rfl
  have hBridge2 : q11EdgeS003G038082P05LogP5 = N3.frac (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049) (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649) := rfl
  have hBridge3 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hInt4 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge8 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge10 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge9.trans hBridge8
  have hInt11 : (4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (362631171340118334328820228907077285208544984930608443019152575226948428491604320042850192215416915771982049 : Int) * (3250072332224195488609 : Int) * (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 : Int) = (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841 : Int) * 4280902691573390125237916810978850864082025896250029533374043642796231610280932556537571644757121430232653162973486055649 * 1337540900749803883096929 := rfl
  have hBridge15 : (q11EdgeS003G038082P05LogP5 * (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841) (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841 : Int) * 5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 = (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841 : Int) * 5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 := rfl
  have hBridge19 : (q11EdgeS003G038082P05LogP5 * (q11EdgeS003G038082P05LogY ^ 2)) = q11EdgeS003G038082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05LogY ^ 2) 5 q11EdgeS003G038082P05LogP5 q11EdgeS003G038082P05LogP6 q11EdgeS003G038082P05LogP5_exact hBridge19
def q11EdgeS003G038082P05LogPositive : QI := ⟨((870609693621 : Rat) / 1099511627776), ((870609693623 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P05LogPositive_exact : logPos q11EdgeS003G038082P05LogArgument q11EdgeS003G038082P05LogK = q11EdgeS003G038082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G038082P05LogArgument q11EdgeS003G038082P05LogK q11EdgeS003G038082P05LogDown q11EdgeS003G038082P05LogUp q11EdgeS003G038082P05LogY q11EdgeS003G038082P05LogH0 q11EdgeS003G038082P05LogP6 q11EdgeS003G038082P05LogPositive
    q11EdgeS003G038082P05LogDown_exact q11EdgeS003G038082P05LogUp_exact q11EdgeS003G038082P05LogY_exact q11EdgeS003G038082P05LogH0_exact q11EdgeS003G038082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05LogDown = N3.frac (606765219535) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G038082P05LogUp = N3.frac (1213530439071) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P05LogY = N3.frac (57009405647) (1156521033423) := rfl
  have hBridge7 : q11EdgeS003G038082P05LogH0 = N3.frac (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044) (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695) := rfl
  have hBridge8 : q11EdgeS003G038082P05LogP6 = N3.frac (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841) (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (606765219535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606765219534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G038082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1156521033423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1156521033422 rfl
  have hInt15 : (0 : Int) * 1156521033423 ≤ (57009405647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57009405647 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G038082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57009405647 : Int) * (235640631847973438951487895220560414491090509224305193574473843888982633796191818996367684262215523607331629776773528481044 : Int) * (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) = (13433732367936505016066963772839161204393035907760210092216037270858363004225550932986725731666662700270873625197706144027345146055468 : Int) * 1156521033423 * 235449648036536456888085424603836797524511424293751624335572400353792738565451290609566440461641678662795923963541733060695 := rfl
  have hBridge21 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0) = N3.frac (13433732367936505016066963772839161204393035907760210092216037270858363004225550932986725731666662700270873625197706144027345146055468) (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (13433732367936505016066963772839161204393035907760210092216037270858363004225550932986725731666662700270873625197706144027345146055468 : Int) * (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) = (26867464735873010032133927545678322408786071815520420184432074541716726008451101865973451463333325400541747250395412288054690292110936 : Int) * 1 * 272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) = N3.frac (26867464735873010032133927545678322408786071815520420184432074541716726008451101865973451463333325400541747250395412288054690292110936) (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6622103479206895738563143189982461430731804507498734071196753378903837437339985967884342007432887405369228981375251554100516216012495991159273816417870205583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57009405647 : Int) * (1178577536774570232651476243461527552932310323515782431940620632673993354979570026852660391526510312456018241869711581907931979841 : Int) * (6622103479206895738563143189982461430731804507498734071196753378903837437339985967884342007432887405369228981375251554100516216012495991159273816417870205583 : Int) = (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 1156521033423 * 5725882442109332105463658877850545520862156038431548410015132341711105272044099899919146347048829245604886643237023173110986053105831314955001921 := rfl
  have hBridge31 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) = N3.frac (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127) (6622103479206895738563143189982461430731804507498734071196753378903837437339985967884342007432887405369228981375251554100516216012495991159273816417870205583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1156521033423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57009405647 : Int) * (57009405647 : Int) * (1337540900749803883096929 : Int) = (3250072332224195488609 : Int) * 1156521033423 * 1156521033423 := rfl
  have hBridge36 : (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) = N3.frac (3250072332224195488609) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G038082P05LogY ^ 2) = (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogY) := pow_two q11EdgeS003G038082P05LogY
  have hBridge38 : (q11EdgeS003G038082P05LogY ^ 2) = N3.frac (3250072332224195488609) (1337540900749803883096929) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1337540900749803883096929 - (3250072332224195488609 : Int) * 1) * (1337540900749803883096929 : Int) = (1334290828417579687608320 : Int) * 1 * 1337540900749803883096929 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2)) = N3.frac (1334290828417579687608320) (1337540900749803883096929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6622103479206895738563143189982461430731804507498734071196753378903837437339985967884342007432887405369228981375251554100516216012495991159273816417870205583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1337540900749803883096929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6606012520577644960806972403050036433946936305117238133429481184012989071759578297835814576116959796681833595314587880847589988750234325053094499678043504640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1334290828417579687608320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 1337540900749803883096929 * (6606012520577644960806972403050036433946936305117238133429481184012989071759578297835814576116959796681833595314587880847589988750234325053094499678043504640 : Int) = (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 6622103479206895738563143189982461430731804507498734071196753378903837437339985967884342007432887405369228981375251554100516216012495991159273816417870205583 * (1334290828417579687608320 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))) = N3.frac (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127) (6606012520577644960806972403050036433946936305117238133429481184012989071759578297835814576116959796681833595314587880847589988750234325053094499678043504640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6606012520577644960806972403050036433946936305117238133429481184012989071759578297835814576116959796681833595314587880847589988750234325053094499678043504640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * (3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 : Int) = (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 1 * 6606012520577644960806972403050036433946936305117238133429481184012989071759578297835814576116959796681833595314587880847589988750234325053094499678043504640 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2)))) = N3.frac (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127) (3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G038082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G038082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G038082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1213530439071 : Int) * 549755813888 - (606765219535 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1213530439070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (606765219535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1213530439070 : Int) = (1 : Int) * 1099511627776 * (606765219535 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) / q11EdgeS003G038082P05LogDown) = N3.frac (1) (1213530439070) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((26867464735873010032133927545678322408786071815520420184432074541716726008451101865973451463333325400541747250395412288054690292110936 : Int) * 3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 - (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985) * (2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368 : Int) = (238993411866053999993074355295459792618091840395440588885355167852607435019057313502075385740552413697998571971904291062773080706336191535042742682136298357 : Int) * 272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 * 3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) = N3.frac (238993411866053999993074355295459792618091840395440588885355167852607435019057313502075385740552413697998571971904291062773080706336191535042742682136298357) (2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G038082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((238993411866053999993074355295459792618091840395440588885355167852607435019057313502075385740552413697998571971904291062773080706336191535042742682136298357 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368) * (1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000 : Int) = (914543959986124599853898825934248804491539662959514117480842886935497891042926177444542723747966224253745935444391894432963732608454577278504573527131144933462996723733753 : Int) * 2422204590878469818962556547785013359113876645209653982257476434138095992978512042539798677909551925450005651615348889644116329208419252519467983215282618368 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogK : Rat) * L2.lo)) = N3.frac (914543959986124599853898825934248804491539662959514117480842886935497891042926177444542723747966224253745935444391894432963732608454577278504573527131144933462996723733753) (1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((26867464735873010032133927545678322408786071815520420184432074541716726008451101865973451463333325400541747250395412288054690292110936 : Int) * 3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 + (67190004880423534387319173536881955703385343566197043869099011065049469481412775058485998961664667957133860797182147295883360445639395562127 : Int) * 272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985) * (36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520 : Int) = (3584901177990811478076222698749653410293195417334634307757885974124076645464103133619459377189337492161955736201259422886533748602283382459570944298746842149 : Int) * 272302470266296765981823441918733083443882760597379256498261068197405068823268993140144875332677435398225230724867415294543386182608985 * 3303006260288822480403486201525018216973468152558619066714740592006494535879789148917907288058479898340916797657293940423794994375117162526547249839021752320 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) = N3.frac (3584901177990811478076222698749653410293195417334634307757885974124076645464103133619459377189337492161955736201259422886533748602283382459570944298746842149) (36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1213530439070 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3584901177990811478076222698749653410293195417334634307757885974124076645464103133619459377189337492161955736201259422886533748602283382459570944298746842149 : Int) * 1213530439070 + (1 : Int) * 36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520) * (7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104 : Int) = (716980235604150290261842975697053866767693107572627804952659774434255722148963374590313991428128083823781082370632838701622192524302380432560096697346831777 : Int) * 36333068863177047284438348216775200386708149678144809733862146512071439894677680638096980168643278881750084774230233344661744938126288787792019748229239275520 * 1213530439070 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) / q11EdgeS003G038082P05LogDown)) = N3.frac (716980235604150290261842975697053866767693107572627804952659774434255722148963374590313991428128083823781082370632838701622192524302380432560096697346831777) (7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G038082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((716980235604150290261842975697053866767693107572627804952659774434255722148963374590313991428128083823781082370632838701622192524302380432560096697346831777 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104) * (3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000 : Int) = (2743631879961229238886021335315845081749644001862656559888596423568593119920696268094556383498139843099584651239338241515774364787100340577447646991383361359626662952976661 : Int) * 7266613772635409456887669643355040077341629935628961946772429302414287978935536127619396033728655776350016954846046668932348987625257757558403949645847855104 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) / q11EdgeS003G038082P05LogDown)) + ((q11EdgeS003G038082P05LogK : Rat) * L2.hi)) = N3.frac (2743631879961229238886021335315845081749644001862656559888596423568593119920696268094556383498139843099584651239338241515774364787100340577447646991383361359626662952976661) (3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (870609693621 : Int) * 1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000 ≤ (914543959986124599853898825934248804491539662959514117480842886935497891042926177444542723747966224253745935444391894432963732608454577278504573527131144933462996723733753 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 252436795670112582681577430701282753429493030533181080948595592785178182691371719640697988869385158710583319414980433689156301388783868894051778692010740375453733463523328 rfl
  have hInt114 : (914543959986124599853898825934248804491539662959514117480842886935497891042926177444542723747966224253745935444391894432963732608454577278504573527131144933462996723733753 : Int) * 1099511627776 < ((870609693621 : Int)+1) * 1154997153701052579385069154636866263920725176434351912621248452252433773507362386007212962107444727635386300857233471700723805050096155414327613456384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902560358030939996703491723935583510491232145901170831672652859467255590815990666366514973238059568924802981442253038011567503661312286520275834764373259624546266536476671 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogK : Rat) * L2.lo))) = N3.frac (870609693621) 1099511627776 := root129_rdn_cert (870609693621 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((870609693623 : Int)-1) * 3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000 < (2743631879961229238886021335315845081749644001862656559888596423568593119920696268094556383498139843099584651239338241515774364787100340577447646991383361359626662952976661 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431907665411205686335904824963851541805251020810593069936602002968804034734452637242794638676849408874199414382815837278300474629866077726192594616988711078283480647335935 rfl
  have hInt118 : (2743631879961229238886021335315845081749644001862656559888596423568593119920696268094556383498139843099584651239338241515774364787100340577447646991383361359626662952976661 : Int) * 1099511627776 ≤ (870609693623 : Int) * 3464991461103157738155207463910598791762175529303055737863745356757301320522087158021638886322334182906158902571700415102171415150288466242982840369152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3033083795691952051819302638946747249956924508492462667927143353788497285787634520778844247645484774031959488188884577823870940520422388516790245752163288921716519352664064 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) / q11EdgeS003G038082P05LogDown)) + ((q11EdgeS003G038082P05LogK : Rat) * L2.hi))) = N3.frac (870609693623) 1099511627776 := root129_rup_cert (870609693623 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G038082P05LogPositive.lo = N3.frac (870609693621) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G038082P05LogPositive.hi = N3.frac (870609693623) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (870609693621 : Int) * 1099511627776 = (870609693621 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogK : Rat) * L2.lo))) = q11EdgeS003G038082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (870609693623 : Int) * 1099511627776 = (870609693623 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G038082P05LogY * q11EdgeS003G038082P05LogP6) / ((1 : Rat) - (q11EdgeS003G038082P05LogY ^ 2))))) + ((q11EdgeS003G038082P05LogUp - q11EdgeS003G038082P05LogDown) / q11EdgeS003G038082P05LogDown)) + ((q11EdgeS003G038082P05LogK : Rat) * L2.hi))) = q11EdgeS003G038082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G038082P05LogValue : QI := ⟨((870609693621 : Rat) / 1099511627776), ((870609693623 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G038082P05LogValue_exact : logI q11EdgeS003G038082P05LogArgument = q11EdgeS003G038082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G038082P05LogArgument q11EdgeS003G038082P05LogK q11EdgeS003G038082P05LogPositive q11EdgeS003G038082P05LogValue q11EdgeS003G038082P05LogK_exact q11EdgeS003G038082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05LogArgument = N3.frac (15441555543297939003232714040126250248265209) (6995362178062185485539464069748093506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6995362178062185485539464069748093506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6995362178062185485539464069748093506249999 rfl
  have hInt7 : (0 : Int) * 6995362178062185485539464069748093506250000 < (15441555543297939003232714040126250248265209 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15441555543297939003232714040126250248265208 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G038082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P05LogPositive.lo = N3.frac (870609693621) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G038082P05LogPositive.hi = N3.frac (870609693623) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G038082P05LogValue.lo = N3.frac (870609693621) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G038082P05LogValue.hi = N3.frac (870609693623) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (870609693621 : Int) * 1099511627776 = (870609693621 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G038082P05LogPositive.lo = q11EdgeS003G038082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (870609693623 : Int) * 1099511627776 = (870609693623 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G038082P05LogPositive.hi = q11EdgeS003G038082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G038082P05AtanMagnitude : Rat := ((3679974457683631510453 : Rat) / 1378166729425000000000)
def q11EdgeS003G038082P05AtanReduced : Rat := ((1378166729425000000000 : Rat) / 3679974457683631510453)
def q11EdgeS003G038082P05AtanRatio : Rat := ((107805438824492264091 : Rat) / 946944974127030943636)
def q11EdgeS003G038082P05AtanDown : Rat := ((31293617043 : Rat) / 274877906944)
def q11EdgeS003G038082P05AtanUp : Rat := ((125174468173 : Rat) / 1099511627776)
def q11EdgeS003G038082P05AtanIndex : Nat := 1
theorem q11EdgeS003G038082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G038082P05AtanArgument = q11EdgeS003G038082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G038082P05AtanArgument = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt5 : (0 : Int) * 1378166729425000000000 ≤ (3679974457683631510453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3679974457683631510453 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G038082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G038082P05AtanMagnitude = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hInt8 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3679974457683631510453 : Int) * 1378166729425000000000 = (3679974457683631510453 : Int) * 1378166729425000000000 := rfl
  have hBridge11 : q11EdgeS003G038082P05AtanArgument = q11EdgeS003G038082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G038082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G038082P05AtanMagnitude = q11EdgeS003G038082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G038082P05AtanMagnitude = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt5 : (1 : Int) * 1378166729425000000000 < (3679974457683631510453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301807728258631510452 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1378166729425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1378166729425000000000 * (3679974457683631510453 : Int) = (1378166729425000000000 : Int) * 1 * (3679974457683631510453 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G038082P05AtanMagnitude) = N3.frac (1378166729425000000000) (3679974457683631510453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G038082P05AtanReduced = N3.frac (1378166729425000000000) (3679974457683631510453) := rfl
  have hInt14 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1378166729425000000000 : Int) * 3679974457683631510453 = (1378166729425000000000 : Int) * 3679974457683631510453 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G038082P05AtanMagnitude) = q11EdgeS003G038082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G038082P05AtanIndex_exact : atIdx q11EdgeS003G038082P05AtanReduced = q11EdgeS003G038082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G038082P05AtanReduced = N3.frac (1378166729425000000000) (3679974457683631510453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (3679974457683631510453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3679974457683631510452 rfl
  have hInt12 : (1 : Int) * 3679974457683631510453 ≤ (1378166729425000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7345359377716368489547 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G038082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (3679974457683631510453 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3679974457683631510452 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1378166729425000000000 : Int) * 8 < (3 : Int) * 3679974457683631510453 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14589537650894531358 rfl
  have hBridge25 : q11EdgeS003G038082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G038082P05AtanIndex]
theorem q11EdgeS003G038082P05AtanRatio_exact : (q11EdgeS003G038082P05AtanReduced - (q11EdgeS003G038082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G038082P05AtanReduced * ((q11EdgeS003G038082P05AtanIndex : Rat) / 4)) = q11EdgeS003G038082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G038082P05AtanReduced = N3.frac (1378166729425000000000) (3679974457683631510453) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G038082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G038082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G038082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14719897830734526041812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1378166729425000000000 : Int) * 4 - (1 : Int) * 3679974457683631510453) * (14719897830734526041812 : Int) = (1832692460016368489547 : Int) * 3679974457683631510453 * 4 := rfl
  have hBridge16 : (q11EdgeS003G038082P05AtanReduced - ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (1832692460016368489547) (14719897830734526041812) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1378166729425000000000 : Int) * (1 : Int) * (3679974457683631510453 : Int) = (344541682356250000000 : Int) * 3679974457683631510453 * 4 := rfl
  have hBridge22 : (q11EdgeS003G038082P05AtanReduced * ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (344541682356250000000) (3679974457683631510453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 3679974457683631510453 + (344541682356250000000 : Int) * 1) * (3679974457683631510453 : Int) = (4024516140039881510453 : Int) * 1 * 3679974457683631510453 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G038082P05AtanReduced * ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (4024516140039881510453) (3679974457683631510453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (14719897830734526041812 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3679974457683631510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (946944974127030943636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4024516140039881510453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1832692460016368489547 : Int) * 3679974457683631510453 * (946944974127030943636 : Int) = (107805438824492264091 : Int) * 14719897830734526041812 * (4024516140039881510453 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P05AtanReduced - ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P05AtanReduced * ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (107805438824492264091) (946944974127030943636) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G038082P05AtanRatio = N3.frac (107805438824492264091) (946944974127030943636) := rfl
  have hInt35 : (946944974127030943636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (946944974127030943636 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (107805438824492264091 : Int) * 946944974127030943636 = (107805438824492264091 : Int) * 946944974127030943636 := rfl
  have hBridge38 : ((q11EdgeS003G038082P05AtanReduced - ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G038082P05AtanReduced * ((q11EdgeS003G038082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G038082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G038082P05AtanDown_exact : rdn q11EdgeS003G038082P05AtanRatio = q11EdgeS003G038082P05AtanDown := by
  have hBridge1 : q11EdgeS003G038082P05AtanRatio = N3.frac (107805438824492264091) (946944974127030943636) := rfl
  have hInt2 : 0 < (946944974127030943636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (125174468172 : Int) * 946944974127030943636 ≤ (107805438824492264091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524078928391475038224 rfl
  have hInt4 : (107805438824492264091 : Int) * 1099511627776 < ((125174468172 : Int)+1) * 946944974127030943636 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422866045735555905411 rfl
  have hBridge5 : (rdn q11EdgeS003G038082P05AtanRatio) = N3.frac (125174468172) 1099511627776 := root129_rdn_cert (125174468172 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125174468172 : Int) * 274877906944 = (31293617043 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G038082P05AtanRatio) = q11EdgeS003G038082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G038082P05AtanUp_exact : rup q11EdgeS003G038082P05AtanRatio = q11EdgeS003G038082P05AtanUp := by
  have hBridge1 : q11EdgeS003G038082P05AtanRatio = N3.frac (107805438824492264091) (946944974127030943636) := rfl
  have hInt2 : 0 < (946944974127030943636 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((125174468173 : Int)-1) * 946944974127030943636 < (107805438824492264091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524078928391475038223 rfl
  have hInt4 : (107805438824492264091 : Int) * 1099511627776 ≤ (125174468173 : Int) * 946944974127030943636 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 422866045735555905412 rfl
  have hBridge5 : (rup q11EdgeS003G038082P05AtanRatio) = N3.frac (125174468173) 1099511627776 := root129_rup_cert (125174468173 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G038082P05AtanUp = N3.frac (125174468173) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (125174468173 : Int) * 1099511627776 = (125174468173 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G038082P05AtanRatio) = q11EdgeS003G038082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G038082P05AtanH0 : Rat := ((944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797 : Rat) / (385 * 2 ^ 380))
def q11EdgeS003G038082P05AtanH1 : Rat := ((12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS003G038082P05AtanH2 : Rat := ((32910229319562523094505771237039614813524604650126566153382066628201717 : Rat) / (385 * 2 ^ 228))
def q11EdgeS003G038082P05AtanH3 : Rat := ((62172559506799886127556675451988063807907946871 : Rat) / (77 * 2 ^ 152))
def q11EdgeS003G038082P05AtanH4 : Rat := ((822322886776352097035855 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G038082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G038082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G038082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G038082P05AtanP1 : Rat := ((979290467633940063849 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G038082P05AtanP2 : Rat := ((959009819998701011755274059518874196694801 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G038082P05AtanP3 : Rat := ((939149175092068599716989339948423444249390062235367730706349049 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G038082P05AtanP4 : Rat := ((919699834853940915034488207110189596129689583125979156852945902930193036992740429601 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G038082P05AtanP5 : Rat := ((900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G038082P05AtanP6 : Rat := ((882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G038082P05AtanH6_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 6 0 = q11EdgeS003G038082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G038082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G038082P05AtanH5_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 5 1 = q11EdgeS003G038082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-979290467633940063849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH6)) = q11EdgeS003G038082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 5 0 q11EdgeS003G038082P05AtanH6 q11EdgeS003G038082P05AtanH5 q11EdgeS003G038082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_975b5cdd1d03340e : q11EdgeS003G038082P05AtanH4 = N3.frac (822322886776352097035855) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanH4_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 4 2 = q11EdgeS003G038082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH4 = N3.frac (822322886776352097035855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_975b5cdd1d03340e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-979290467633940063849 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-979290467633940063849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH5) = N3.frac (-979290467633940063849) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-979290467633940063849 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (822322886776352097035855 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH5)) = N3.frac (822322886776352097035855) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (822322886776352097035855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (822322886776352097035855 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH5)) = q11EdgeS003G038082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 4 1 q11EdgeS003G038082P05AtanH5 q11EdgeS003G038082P05AtanH4 q11EdgeS003G038082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_191b06141e2923f0 : q11EdgeS003G038082P05AtanH3 = N3.frac (62172559506799886127556675451988063807907946871) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanH3_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 3 3 = q11EdgeS003G038082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH3 = N3.frac (62172559506799886127556675451988063807907946871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_191b06141e2923f0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH4 = N3.frac (822322886776352097035855) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_975b5cdd1d03340e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-979290467633940063849 : Int) * (822322886776352097035855 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-89476996037478377001129600541388884704700655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH4) = N3.frac (-89476996037478377001129600541388884704700655) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-89476996037478377001129600541388884704700655 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62172559506799886127556675451988063807907946871 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH4)) = N3.frac (62172559506799886127556675451988063807907946871) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62172559506799886127556675451988063807907946871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62172559506799886127556675451988063807907946871 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH4)) = q11EdgeS003G038082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 3 2 q11EdgeS003G038082P05AtanH4 q11EdgeS003G038082P05AtanH3 q11EdgeS003G038082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b0d8920ca8e2bbbc : q11EdgeS003G038082P05AtanH2 = N3.frac (32910229319562523094505771237039614813524604650126566153382066628201717) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanH2_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 2 4 = q11EdgeS003G038082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH2 = N3.frac (32910229319562523094505771237039614813524604650126566153382066628201717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b0d8920ca8e2bbbc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH3 = N3.frac (62172559506799886127556675451988063807907946871) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_191b06141e2923f0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-979290467633940063849 : Int) * (62172559506799886127556675451988063807907946871 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-60884994873413026504798270033714035279271455688683828667516239766479 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH3) = N3.frac (-60884994873413026504798270033714035279271455688683828667516239766479) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-60884994873413026504798270033714035279271455688683828667516239766479 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (32910229319562523094505771237039614813524604650126566153382066628201717 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH3)) = N3.frac (32910229319562523094505771237039614813524604650126566153382066628201717) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (32910229319562523094505771237039614813524604650126566153382066628201717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (32910229319562523094505771237039614813524604650126566153382066628201717 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH3)) = q11EdgeS003G038082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 2 3 q11EdgeS003G038082P05AtanH3 q11EdgeS003G038082P05AtanH2 q11EdgeS003G038082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f82b3e6ce6294c8e : q11EdgeS003G038082P05AtanH1 = N3.frac (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanH1_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 1 5 = q11EdgeS003G038082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH1 = N3.frac (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f82b3e6ce6294c8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH2 = N3.frac (32910229319562523094505771237039614813524604650126566153382066628201717) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b0d8920ca8e2bbbc
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-979290467633940063849 : Int) * (32910229319562523094505771237039614813524604650126566153382066628201717 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-32228673860294588353045539564194217767344509132440970678085635310962924456705607619031428733 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH2) = N3.frac (-32228673860294588353045539564194217767344509132440970678085635310962924456705607619031428733) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-32228673860294588353045539564194217767344509132440970678085635310962924456705607619031428733 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH2)) = N3.frac (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH2)) = q11EdgeS003G038082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 1 4 q11EdgeS003G038082P05AtanH2 q11EdgeS003G038082P05AtanH1 q11EdgeS003G038082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fc7d450f71174c9a : q11EdgeS003G038082P05AtanH0 = N3.frac (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanH0_exact : hsum (-q11EdgeS003G038082P05AtanDown ^ 2) 0 6 = q11EdgeS003G038082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge8 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (-979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G038082P05AtanH0 = N3.frac (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc7d450f71174c9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G038082P05AtanH1 = N3.frac (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f82b3e6ce6294c8e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-979290467633940063849 : Int) * (12451455592639550526354488821909186818775011777584844391884368262090100033172037287232633549961 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-4064530590013074583678229320357851197439097444525154184966212415396032817018729022525112394216946662321898623819963 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH1) = N3.frac (-4064530590013074583678229320357851197439097444525154184966212415396032817018729022525112394216946662321898623819963) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-4064530590013074583678229320357851197439097444525154184966212415396032817018729022525112394216946662321898623819963 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH1)) = N3.frac (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G038082P05AtanDown ^ 2)) * q11EdgeS003G038082P05AtanH1)) = q11EdgeS003G038082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G038082P05AtanDown ^ 2) 0 5 q11EdgeS003G038082P05AtanH1 q11EdgeS003G038082P05AtanH0 q11EdgeS003G038082P05AtanH1_exact hBridge33
theorem q11EdgeS003G038082P05AtanP0_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G038082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G038082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d6e1f079a361e41 : q11EdgeS003G038082P05AtanP1 = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP1_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G038082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP1 = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d6e1f079a361e41
  have hBridge2 : q11EdgeS003G038082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP0 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (979290467633940063849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (979290467633940063849 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP0 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 0 q11EdgeS003G038082P05AtanP0 q11EdgeS003G038082P05AtanP1 q11EdgeS003G038082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0338d05c7aa89f87 : q11EdgeS003G038082P05AtanP2 = N3.frac (959009819998701011755274059518874196694801) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP2_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G038082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP2 = N3.frac (959009819998701011755274059518874196694801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0338d05c7aa89f87
  have hBridge2 : q11EdgeS003G038082P05AtanP1 = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_4d6e1f079a361e41
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (979290467633940063849 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (959009819998701011755274059518874196694801 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP1 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (959009819998701011755274059518874196694801) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (959009819998701011755274059518874196694801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (959009819998701011755274059518874196694801 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP1 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 1 q11EdgeS003G038082P05AtanP1 q11EdgeS003G038082P05AtanP2 q11EdgeS003G038082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a097198379e6608 : q11EdgeS003G038082P05AtanP3 = N3.frac (939149175092068599716989339948423444249390062235367730706349049) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP3_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G038082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP3 = N3.frac (939149175092068599716989339948423444249390062235367730706349049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a097198379e6608
  have hBridge2 : q11EdgeS003G038082P05AtanP2 = N3.frac (959009819998701011755274059518874196694801) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0338d05c7aa89f87
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (959009819998701011755274059518874196694801 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (939149175092068599716989339948423444249390062235367730706349049 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP2 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (939149175092068599716989339948423444249390062235367730706349049) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (939149175092068599716989339948423444249390062235367730706349049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (939149175092068599716989339948423444249390062235367730706349049 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP2 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 2 q11EdgeS003G038082P05AtanP2 q11EdgeS003G038082P05AtanP3 q11EdgeS003G038082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9fc3cd1ca3bed75e : q11EdgeS003G038082P05AtanP4 = N3.frac (919699834853940915034488207110189596129689583125979156852945902930193036992740429601) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP4_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G038082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP4 = N3.frac (919699834853940915034488207110189596129689583125979156852945902930193036992740429601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9fc3cd1ca3bed75e
  have hBridge2 : q11EdgeS003G038082P05AtanP3 = N3.frac (939149175092068599716989339948423444249390062235367730706349049) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6a097198379e6608
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (939149175092068599716989339948423444249390062235367730706349049 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (919699834853940915034488207110189596129689583125979156852945902930193036992740429601 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP3 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (919699834853940915034488207110189596129689583125979156852945902930193036992740429601) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (919699834853940915034488207110189596129689583125979156852945902930193036992740429601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (919699834853940915034488207110189596129689583125979156852945902930193036992740429601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP3 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 3 q11EdgeS003G038082P05AtanP3 q11EdgeS003G038082P05AtanP4 q11EdgeS003G038082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_91ae09752347bd97 : q11EdgeS003G038082P05AtanP5 = N3.frac (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP5_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G038082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP5 = N3.frac (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91ae09752347bd97
  have hBridge2 : q11EdgeS003G038082P05AtanP4 = N3.frac (919699834853940915034488207110189596129689583125979156852945902930193036992740429601) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9fc3cd1ca3bed75e
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (919699834853940915034488207110189596129689583125979156852945902930193036992740429601 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP4 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP4 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 4 q11EdgeS003G038082P05AtanP4 q11EdgeS003G038082P05AtanP5 q11EdgeS003G038082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8b246e766f842163 : q11EdgeS003G038082P05AtanP6 = N3.frac (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanP6_exact : (q11EdgeS003G038082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G038082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G038082P05AtanP6 = N3.frac (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8b246e766f842163
  have hBridge2 : q11EdgeS003G038082P05AtanP5 = N3.frac (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_91ae09752347bd97
  have hBridge3 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (31293617043 : Int) * (31293617043 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (979290467633940063849 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G038082P05AtanDown ^ 2) = (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanDown) := pow_two q11EdgeS003G038082P05AtanDown
  have hBridge10 : (q11EdgeS003G038082P05AtanDown ^ 2) = N3.frac (979290467633940063849) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (900653281356973247503753336713167228104856232773426385958221063312245119204078580974817000557741629594249 : Int) * (979290467633940063849 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G038082P05AtanP5 * (q11EdgeS003G038082P05AtanDown ^ 2)) = N3.frac (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G038082P05AtanP5 * (q11EdgeS003G038082P05AtanDown ^ 2)) = q11EdgeS003G038082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G038082P05AtanDown ^ 2) 5 q11EdgeS003G038082P05AtanP5 q11EdgeS003G038082P05AtanP6 q11EdgeS003G038082P05AtanP5_exact hBridge19
def q11EdgeS003G038082P05AtanSeries : QI := ⟨((2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121 : Rat) / (385 * 2 ^ 494)), ((2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS003G038082P05AtanShifted : QI := ⟨((672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273 : Rat) / (36716461181640625 * 2 ^ 494)), ((672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS003G038082P05AtanPositive : QI := ⟨((2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Rat) / (36716461181640625 * 2 ^ 494)), ((2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS003G038082P05AtanValue : QI := ⟨((1333114089605 : Rat) / 1099511627776), ((1333114089607 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_db2c69a031311e41 : q11EdgeS003G038082P05AtanSeries.lo = N3.frac (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e50aa132d4bcb7e3 : q11EdgeS003G038082P05AtanSeries.hi = N3.frac (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanSeries_exact : atser q11EdgeS003G038082P05AtanRatio = q11EdgeS003G038082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G038082P05AtanRatio q11EdgeS003G038082P05AtanDown q11EdgeS003G038082P05AtanUp q11EdgeS003G038082P05AtanH0 q11EdgeS003G038082P05AtanP6 q11EdgeS003G038082P05AtanSeries
    q11EdgeS003G038082P05AtanDown_exact q11EdgeS003G038082P05AtanUp_exact q11EdgeS003G038082P05AtanH0_exact q11EdgeS003G038082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05AtanDown = N3.frac (31293617043) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G038082P05AtanUp = N3.frac (125174468173) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G038082P05AtanH0 = N3.frac (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_fc7d450f71174c9a
  have hBridge7 : q11EdgeS003G038082P05AtanP6 = N3.frac (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8b246e766f842163
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (31293617043 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31293617043 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G038082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (31293617043 : Int) * (944046243510729081461786173089347855987292128751049656262539597624266647309632901314630669363951335944587587392937797 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (29542621615307479736988287139410564027879434551703597827356700834677113064625198258653063420058245496338164628445890182038074271 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) = N3.frac (29542621615307479736988287139410564027879434551703597827356700834677113064625198258653063420058245496338164628445890182038074271) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (31293617043 : Int) * (882001173076112923943708171246560050002992213544356338166500077045141067526454124159298047400118866905358521000506519023204401 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (27601006941720640132917388800339714135896569334767964940512258182680639591085058633149047423036981613615376080806724215337152955606206243 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) = N3.frac (27601006941720640132917388800339714135896569334767964940512258182680639591085058633149047423036981613615376080806724215337152955606206243) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (27601006941720640132917388800339714135896569334767964940512258182680639591085058633149047423036981613615376080806724215337152955606206243 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (2123154380132356933301337600026131856607428410366766533885558321744664583929619894857619032541306277970413544677440324256704073508169711 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat)) = N3.frac (2123154380132356933301337600026131856607428410366766533885558321744664583929619894857619032541306277970413544677440324256704073508169711) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((29542621615307479736988287139410564027879434551703597827356700834677113064625198258653063420058245496338164628445890182038074271 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (2123154380132356933301337600026131856607428410366766533885558321744664583929619894857619032541306277970413544677440324256704073508169711 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) - ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat))) = N3.frac (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((29542621615307479736988287139410564027879434551703597827356700834677113064625198258653063420058245496338164628445890182038074271 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (2123154380132356933301337600026131856607428410366766533885558321744664583929619894857619032541306277970413544677440324256704073508169711 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (2232177378116470853182459833169152657324401480950119743796506852686814443011482187185042138208257070346670737256229622176216574411693776063694475988591 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) + ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat))) = N3.frac (2232177378116470853182459833169152657324401480950119743796506852686814443011482187185042138208257070346670737256229622176216574411693776063694475988591) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((125174468173 : Int) * 274877906944 - (31293617043 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G038082P05AtanUp - q11EdgeS003G038082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((2232177378116470853182459833169152657324401480950119743796506852686814443011482187185042138208257070346670737256229622176216574411693776063694475988591 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) + ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P05AtanUp - q11EdgeS003G038082P05AtanDown)) = N3.frac (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G038082P05AtanSeries.lo = N3.frac (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db2c69a031311e41
  have hBridge52 : q11EdgeS003G038082P05AtanSeries.hi = N3.frac (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e50aa132d4bcb7e3
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) - ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat))) = q11EdgeS003G038082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanH0) + ((q11EdgeS003G038082P05AtanDown * q11EdgeS003G038082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G038082P05AtanUp - q11EdgeS003G038082P05AtanDown)) = q11EdgeS003G038082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af6fca7b4c0babb6 : q11EdgeS003G038082P05AtanShifted.lo = N3.frac (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42904225ed055f13 : q11EdgeS003G038082P05AtanShifted.hi = N3.frac (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanShifted_exact : atanS q11EdgeS003G038082P05AtanReduced = q11EdgeS003G038082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G038082P05AtanReduced q11EdgeS003G038082P05AtanRatio q11EdgeS003G038082P05AtanIndex q11EdgeS003G038082P05AtanSeries q11EdgeS003G038082P05AtanShifted
    q11EdgeS003G038082P05AtanIndex_exact q11EdgeS003G038082P05AtanRatio_exact q11EdgeS003G038082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G038082P05AtanSeries.lo = N3.frac (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_db2c69a031311e41
  have hBridge9 : q11EdgeS003G038082P05AtanSeries.hi = N3.frac (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e50aa132d4bcb7e3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((244978663126864154172 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (2232177378114836024309757918330510627372381359420532023920524442455722563103738795455416330889216703691613931422192403746814945362016113927093185311121 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G038082P05AtanSeries.lo) = N3.frac (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((244978663126864154174 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (2232177378134380159349103586952287995950761912676593466923842369692150361519293139244156263039014417836257871511646810708594973035976068647823541112431 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G038082P05AtanSeries.hi) = N3.frac (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G038082P05AtanShifted.lo = N3.frac (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6fca7b4c0babb6
  have hBridge21 : q11EdgeS003G038082P05AtanShifted.hi = N3.frac (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42904225ed055f13
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G038082P05AtanSeries.lo) = q11EdgeS003G038082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G038082P05AtanSeries.hi) = q11EdgeS003G038082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G038082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_d189e102c08a63ba : q11EdgeS003G038082P05AtanPositive.lo = N3.frac (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0fb1c956e1d30b4e : q11EdgeS003G038082P05AtanPositive.hi = N3.frac (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G038082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G038082P05AtanPositive_exact : atanP q11EdgeS003G038082P05AtanMagnitude = q11EdgeS003G038082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G038082P05AtanMagnitude q11EdgeS003G038082P05AtanReduced q11EdgeS003G038082P05AtanShifted q11EdgeS003G038082P05AtanPositive
    q11EdgeS003G038082P05AtanReduced_exact q11EdgeS003G038082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05AtanMagnitude = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt7 : (1 : Int) * 1378166729425000000000 < (3679974457683631510453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2301807728258631510452 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G038082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G038082P05AtanShifted.lo = N3.frac (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_af6fca7b4c0babb6
  have hBridge24 : q11EdgeS003G038082P05AtanShifted.hi = N3.frac (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42904225ed055f13
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (672929035695129459552253425045920449950912770122299786970493025485814061205596020163407479495094059717934418777283246944970644868911025673999921212381341604470787391 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P05AtanShifted.hi) = N3.frac (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (672929035693265585586157629474304484541445383705290576831845526224636671902004750378370768575924495005115959897073282063788772206140786623605862897187432566387438273 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P05AtanShifted.lo) = N3.frac (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G038082P05AtanPositive.lo = N3.frac (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d189e102c08a63ba
  have hBridge46 : q11EdgeS003G038082P05AtanPositive.hi = N3.frac (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fb1c956e1d30b4e
  have hInt47 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G038082P05AtanShifted.hi) = q11EdgeS003G038082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G038082P05AtanShifted.lo) = q11EdgeS003G038082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G038082P05AtanValue_exact : atanI q11EdgeS003G038082P05AtanArgument = q11EdgeS003G038082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G038082P05AtanArgument q11EdgeS003G038082P05AtanMagnitude q11EdgeS003G038082P05AtanPositive q11EdgeS003G038082P05AtanValue
    q11EdgeS003G038082P05AtanMagnitude_exact q11EdgeS003G038082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05AtanArgument = N3.frac (3679974457683631510453) (1378166729425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1378166729425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1378166729424999999999 rfl
  have hInt7 : (0 : Int) * 1378166729425000000000 ≤ (3679974457683631510453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3679974457683631510453 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G038082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G038082P05AtanPositive.lo = N3.frac (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d189e102c08a63ba
  have hBridge10 : q11EdgeS003G038082P05AtanPositive.hi = N3.frac (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fb1c956e1d30b4e
  have hInt11 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt12 : (1333114089605 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) ≤ (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1688939670679651394287810516222614412251851393302226502845723368566323292099198102041589177824090797551473430463480924199420672635757852185700400096732012847671803904 rfl
  have hInt13 : (2276911581594334337885199517324607183402445993529151523301370005936235657098051496543739547649466304793175001854129149935609829231106635972785948851969817697042100929 : Int) * 1099511627776 < ((1333114089605 : Int)+1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 188987191619812682402681567324837193550039676894670205092988239958314394534567153812032462300041091349359957789240247386122250233814006943864783903267987152328196095 rfl
  have hBridge14 : (rdn q11EdgeS003G038082P05AtanPositive.lo) = N3.frac (1333114089605) 1099511627776 := root129_rdn_cert (1333114089605 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1333114089607 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1860363917135496648150320709460358455618650814392796036492063336366516001059670779997879969385795814398536360696159525563933060710988035198857074498987486476230459391 rfl
  have hInt17 : (2276911581596198211860684947207720469195365840363897991469026960548397529941336324371399447001804695785261568934959774261295868835140480881107721781511586030773275967 : Int) * 1099511627776 ≤ (1333114089607 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17562945163967428540171374087093150183240255804100671446648272158121685574094475855741670738336074502297027556561646021609862158583823930708109501012513523769540608 rfl
  have hBridge18 : (rup q11EdgeS003G038082P05AtanPositive.hi) = N3.frac (1333114089607) 1099511627776 := root129_rup_cert (1333114089607 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G038082P05AtanValue.lo = N3.frac (1333114089605) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G038082P05AtanValue.hi = N3.frac (1333114089607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1333114089605 : Int) * 1099511627776 = (1333114089605 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G038082P05AtanPositive.lo) = q11EdgeS003G038082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1333114089607 : Int) * 1099511627776 = (1333114089607 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G038082P05AtanPositive.hi) = q11EdgeS003G038082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G038082P05 : EV := ⟨⟨((-229504446385 : Rat) / 1099511627776), ((-229504446381 : Rat) / 1099511627776)⟩, ⟨((870609693621 : Rat) / 2199023255552), ((870609693623 : Rat) / 2199023255552)⟩, ⟨((1333114089605 : Rat) / 1099511627776), ((1333114089607 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G038082P05AtU_exact : edge q11EdgeS003G038082P05U q11EdgeS003G038082Y = q11EdgeS003G038082P05 := by
  refine q11Edge082_exact q11EdgeS003G038082P05U q11EdgeS003G038082Y q11EdgeS003G038082P05LogArgument q11EdgeS003G038082P05AtanArgument q11EdgeS003G038082P05LogValue q11EdgeS003G038082P05AtanValue q11EdgeS003G038082P05
    q11EdgeS003G038082P05LogArgument_exact q11EdgeS003G038082P05AtanArgument_exact q11EdgeS003G038082P05LogValue_exact q11EdgeS003G038082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G038082P05U = N3.frac (3679974457683631510453) (2644874699879407422500) := rfl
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
  have hInt18 : (0 : Int) * 2644874699879407422500 ≤ (3679974457683631510453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3679974457683631510453 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G038082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1057949879951762969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057949879951762968 rfl
  have hInt22 : (0 : Int) * 1057949879951762969 ≤ (551266691770000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 551266691770000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G038082P05LogValue.lo = N3.frac (870609693621) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G038082P05LogValue.hi = N3.frac (870609693623) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (870609693621 : Int) * (2199023255552 : Int) = (870609693621 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) = N3.frac (870609693621) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (870609693623 : Int) * (2199023255552 : Int) = (870609693623 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) = N3.frac (870609693623) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G038082P05AtanValue.lo = N3.frac (1333114089605) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G038082P05AtanValue.hi = N3.frac (1333114089607) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((870609693621 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1328413561931 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1328413561931) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679974457683631510453 : Int) * (-1328413561931 : Int) * (5816140973055933452030543134720000 : Int) = (-4888527977146612966316139389364743 : Int) * 2644874699879407422500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4888527977146612966316139389364743) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (551266691770000000 : Int) * (1333114089605 : Int) * (9087720270399896018797723648 : Int) = (5741417140066591375397265625 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.lo) = N3.frac (5741417140066591375397265625) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4888527977146612966316139389364743 : Int) * 9087720270399896018797723648 + (5741417140066591375397265625 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (-1214021007503994486061889389364743 : Int) * 5816140973055933452030543134720000 * 9087720270399896018797723648 := rfl
  have hBridge57 : ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.lo)) = N3.frac (-1214021007503994486061889389364743) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((870609693623 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1328413561929 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1328413561929) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2644874699879407422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3679974457683631510453 : Int) * (-1328413561929 : Int) * (5816140973055933452030543134720000 : Int) = (-4888527977139253017400772126343837 : Int) * 2644874699879407422500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) - (1 : Rat))) = N3.frac (-4888527977139253017400772126343837) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1057949879951762969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (551266691770000000 : Int) * (1333114089607 : Int) * (9087720270399896018797723648 : Int) = (5741417140075204917456171875 : Int) * 1057949879951762969 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.hi) = N3.frac (5741417140075204917456171875) (9087720270399896018797723648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9087720270399896018797723648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5816140973055933452030543134720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4888527977139253017400772126343837 : Int) * 9087720270399896018797723648 + (5741417140075204917456171875 : Int) * 5816140973055933452030543134720000) * (5816140973055933452030543134720000 : Int) = (-1214021007491121870228822126343837 : Int) * 5816140973055933452030543134720000 * 9087720270399896018797723648 := rfl
  have hBridge77 : ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.hi)) = N3.frac (-1214021007491121870228822126343837) (5816140973055933452030543134720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-229504446385 : Int) * 5816140973055933452030543134720000 ≤ (-1214021007503994486061889389364743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3340720355635209866284833473298432 rfl
  have hInt80 : (-1214021007503994486061889389364743 : Int) * 1099511627776 < ((-229504446385 : Int)+1) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2475420617420723585745709661421567 rfl
  have hBridge81 : (rdn ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.lo))) = N3.frac (-229504446385) 1099511627776 := root129_rdn_cert (-229504446385 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5816140973055933452030543134720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-229504446381 : Int)-1) * 5816140973055933452030543134720000 < (-1214021007491121870228822126343837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45888224818306161206691247423487 rfl
  have hInt84 : (-1214021007491121870228822126343837 : Int) * 1099511627776 ≤ (-229504446381 : Int) * 5816140973055933452030543134720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5770252748237627290823851887296512 rfl
  have hBridge85 : (rup ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.hi))) = N3.frac (-229504446381) 1099511627776 := root129_rup_cert (-229504446381 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G038082P05.g.lo = N3.frac (-229504446385) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-229504446385 : Int) * 1099511627776 = (-229504446385 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.lo))) = q11EdgeS003G038082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G038082P05.g.hi = N3.frac (-229504446381) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-229504446381 : Int) * 1099511627776 = (-229504446381 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G038082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G038082Y * q11EdgeS003G038082P05AtanValue.hi))) = q11EdgeS003G038082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G038082P05.l.lo = N3.frac (870609693621) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870609693621 : Int) * 2199023255552 = (870609693621 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.lo) = q11EdgeS003G038082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G038082P05.l.hi = N3.frac (870609693623) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (870609693623 : Int) * 2199023255552 = (870609693623 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G038082P05LogValue.hi) = q11EdgeS003G038082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G038082P05.a.lo = N3.frac (1333114089605) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1333114089605 : Int) * 1099511627776 = (1333114089605 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G038082P05AtanValue.lo = q11EdgeS003G038082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G038082P05.a.hi = N3.frac (1333114089607) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1333114089607 : Int) * 1099511627776 = (1333114089607 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G038082P05AtanValue.hi = q11EdgeS003G038082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G038082P05_exact : edge (q11EdgeS003G038082X - pinnedEdge 5) q11EdgeS003G038082Y = q11EdgeS003G038082P05 := by
  rw [q11EdgeS003G038082P05U_exact]
  exact q11EdgeS003G038082P05AtU_exact

end Li2Lean.P0.Q11Data
end
