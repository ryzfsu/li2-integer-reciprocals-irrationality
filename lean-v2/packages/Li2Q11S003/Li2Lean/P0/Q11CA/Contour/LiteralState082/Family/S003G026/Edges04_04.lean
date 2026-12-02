/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G026.Coordinates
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
def q11EdgeS003G026082P04U : Rat := ((510054175605323184259 : Rat) / 320910158181156205000)
def q11EdgeS003G026082P04LogArgument : Rat := ((273937671589238752152766870051455265379081 : Rat) / 102983329623854696771278350610002025000000)
def q11EdgeS003G026082P04AtanArgument : Rat := ((510054175605323184259 : Rat) / 117398507387500000000)
theorem q11EdgeS003G026082P04U_exact : q11EdgeS003G026082X - pinnedEdge 4 = q11EdgeS003G026082P04U := by
  have hBridge1 : q11EdgeS003G026082X = N3.frac (750736794241190338009) (320910158181156205000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750736794241190338009 : Int) * 32 - (24 : Int) * 320910158181156205000) * (320910158181156205000 : Int) = (510054175605323184259 : Int) * 320910158181156205000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G026082X - pinnedEdge 4) = N3.frac (510054175605323184259) (320910158181156205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G026082P04U = N3.frac (510054175605323184259) (320910158181156205000) := rfl
  have hInt9 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (510054175605323184259 : Int) * 320910158181156205000 = (510054175605323184259 : Int) * 320910158181156205000 := rfl
  have hBridge12 : (q11EdgeS003G026082X - pinnedEdge 4) = q11EdgeS003G026082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G026082P04LogArgument_exact : q11EdgeS003G026082P04U ^ 2 + q11EdgeS003G026082Y ^ 2 = q11EdgeS003G026082P04LogArgument := by
  have hBridge1 : q11EdgeS003G026082P04U = N3.frac (510054175605323184259) (320910158181156205000) := rfl
  have hInt2 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (510054175605323184259 : Int) * (510054175605323184259 : Int) * (102983329623854696771278350610002025000000 : Int) = (260155262052425860077610620051455265379081 : Int) * 320910158181156205000 * 320910158181156205000 := rfl
  have hBridge6 : (q11EdgeS003G026082P04U * q11EdgeS003G026082P04U) = N3.frac (260155262052425860077610620051455265379081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04U ^ 2) = (q11EdgeS003G026082P04U * q11EdgeS003G026082P04U) := pow_two q11EdgeS003G026082P04U
  have hBridge8 : (q11EdgeS003G026082P04U ^ 2) = N3.frac (260155262052425860077610620051455265379081) (102983329623854696771278350610002025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt10 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23479701477500000 : Int) * (23479701477500000 : Int) * (4119333184954187870851134024400081 : Int) = (551296381472515683006250000000000 : Int) * 64182031636231241 * 64182031636231241 := rfl
  have hBridge14 : (q11EdgeS003G026082Y * q11EdgeS003G026082Y) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G026082Y ^ 2) = (q11EdgeS003G026082Y * q11EdgeS003G026082Y) := pow_two q11EdgeS003G026082Y
  have hBridge16 : (q11EdgeS003G026082Y ^ 2) = N3.frac (551296381472515683006250000000000) (4119333184954187870851134024400081) := hBridge15.trans hBridge14
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4119333184954187870851134024400081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((260155262052425860077610620051455265379081 : Int) * 4119333184954187870851134024400081 + (551296381472515683006250000000000 : Int) * 102983329623854696771278350610002025000000) * (102983329623854696771278350610002025000000 : Int) = (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 * 4119333184954187870851134024400081 := rfl
  have hBridge21 : ((q11EdgeS003G026082P04U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G026082P04LogArgument = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := rfl
  have hInt23 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 = (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 := rfl
  have hBridge26 : ((q11EdgeS003G026082P04U ^ 2) + (q11EdgeS003G026082Y ^ 2)) = q11EdgeS003G026082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G026082P04AtanArgument_exact : q11EdgeS003G026082P04U / q11EdgeS003G026082Y = q11EdgeS003G026082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G026082P04U = N3.frac (510054175605323184259) (320910158181156205000) := rfl
  have hBridge2 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
  have hInt3 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (23479701477500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (510054175605323184259 : Int) * 64182031636231241 * (117398507387500000000 : Int) = (510054175605323184259 : Int) * 320910158181156205000 * (23479701477500000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G026082P04U / q11EdgeS003G026082Y) = N3.frac (510054175605323184259) (117398507387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G026082P04AtanArgument = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hInt10 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (510054175605323184259 : Int) * 117398507387500000000 = (510054175605323184259 : Int) * 117398507387500000000 := rfl
  have hBridge13 : (q11EdgeS003G026082P04U / q11EdgeS003G026082Y) = q11EdgeS003G026082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G026082P04LogK : Int := 1
def q11EdgeS003G026082P04LogDown : Rat := ((365590305123 : Rat) / 274877906944)
def q11EdgeS003G026082P04LogUp : Rat := ((1462361220493 : Rat) / 1099511627776)
def q11EdgeS003G026082P04LogY : Rat := ((90712398179 : Rat) / 640468212067)
theorem q11EdgeS003G026082P04LogK_exact : logRed q11EdgeS003G026082P04LogArgument = q11EdgeS003G026082P04LogK := by
  have hBridge1 : q11EdgeS003G026082P04LogArgument = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := rfl
  have hInt2 : (102983329623854696771278350610002025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11540544045013659125511490263413424115321 : Int) * 273937671589238752152766870051455265379081 + (-30698072941621063054009589658352748842885 : Int) * 102983329623854696771278350610002025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G026082P04LogArgument.num = (273937671589238752152766870051455265379081 : Int) ∧ q11EdgeS003G026082P04LogArgument.den = (102983329623854696771278350610002025000000 : Nat) := N3.canonical hInt2 (11540544045013659125511490263413424115321) (-30698072941621063054009589658352748842885) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 273937671589238752152766870051455265379081 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (273937671589238752152766870051455265379081 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 273937671589238752152766870051455265379081 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 102983329623854696771278350610002025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (102983329623854696771278350610002025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 102983329623854696771278350610002025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (273937671589238752152766870051455265379081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G026082P04LogArgument / pow2z (1 : Int)) = N3.frac (273937671589238752152766870051455265379081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (205966659247709393542556701220004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205966659247709393542556701220004049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (273937671589238752152766870051455265379081 : Int) * 3 ≤ (4 : Int) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2053622223121317711926194725650403862757 rfl
  have hBridge42 : (q11EdgeS003G026082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (205966659247709393542556701220004050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205966659247709393542556701220004049999999 rfl
  have hInt45 : (2 : Int) * 205966659247709393542556701220004050000000 ≤ (273937671589238752152766870051455265379081 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 409879696272297469373187207714357696137243 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G026082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G026082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G026082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 273937671589238752152766870051455265379081 : Int) - (Nat.log2 102983329623854696771278350610002025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G026082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G026082P04LogDown_exact : rdn (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK) = q11EdgeS003G026082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogArgument = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273937671589238752152766870051455265379081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK) = N3.frac (273937671589238752152766870051455265379081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205966659247709393542556701220004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1462361220492 : Int) * 205966659247709393542556701220004050000000 ≤ (273937671589238752152766870051455265379081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 111021927961364374321735751416415408953856 rfl
  have hInt18 : (273937671589238752152766870051455265379081 : Int) * 1099511627776 < ((1462361220492 : Int)+1) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94944731286345019220820949803588641046143 rfl
  have hBridge19 : (rdn (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK)) = N3.frac (1462361220492) 1099511627776 := root129_rdn_cert (1462361220492 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P04LogDown = N3.frac (365590305123) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462361220492 : Int) * 274877906944 = (365590305123 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK)) = q11EdgeS003G026082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P04LogUp_exact : rup (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK) = q11EdgeS003G026082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G026082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G026082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G026082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogArgument = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := rfl
  have hInt10 : (102983329623854696771278350610002025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205966659247709393542556701220004050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (273937671589238752152766870051455265379081 : Int) * 1 * (205966659247709393542556701220004050000000 : Int) = (273937671589238752152766870051455265379081 : Int) * 102983329623854696771278350610002025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK) = N3.frac (273937671589238752152766870051455265379081) (205966659247709393542556701220004050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (205966659247709393542556701220004050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1462361220493 : Int)-1) * 205966659247709393542556701220004050000000 < (273937671589238752152766870051455265379081 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111021927961364374321735751416415408953855 rfl
  have hInt18 : (273937671589238752152766870051455265379081 : Int) * 1099511627776 ≤ (1462361220493 : Int) * 205966659247709393542556701220004050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 94944731286345019220820949803588641046144 rfl
  have hBridge19 : (rup (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK)) = N3.frac (1462361220493) 1099511627776 := root129_rup_cert (1462361220493 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G026082P04LogUp = N3.frac (1462361220493) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1462361220493 : Int) * 1099511627776 = (1462361220493 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G026082P04LogArgument / pow2z q11EdgeS003G026082P04LogK)) = q11EdgeS003G026082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G026082P04LogY_exact : logCoordinate q11EdgeS003G026082P04LogDown = q11EdgeS003G026082P04LogY := by
  have hBridge1 : q11EdgeS003G026082P04LogDown = N3.frac (365590305123) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((365590305123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (90712398179 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G026082P04LogDown - (1 : Rat)) = N3.frac (90712398179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((365590305123 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (640468212067 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G026082P04LogDown + (1 : Rat)) = N3.frac (640468212067) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90712398179 : Int) * 274877906944 * (640468212067 : Int) = (90712398179 : Int) * 274877906944 * (640468212067 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G026082P04LogDown - (1 : Rat)) / (q11EdgeS003G026082P04LogDown + (1 : Rat))) = N3.frac (90712398179) (640468212067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G026082P04LogDown = ((q11EdgeS003G026082P04LogDown - (1 : Rat)) / (q11EdgeS003G026082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G026082P04LogDown = N3.frac (90712398179) (640468212067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt23 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90712398179 : Int) * 640468212067 = (90712398179 : Int) * 640468212067 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G026082P04LogDown = q11EdgeS003G026082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G026082P04LogH0 : Rat := ((40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292 : Rat) / 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785)
def q11EdgeS003G026082P04LogH1 : Rat := ((33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427 : Rat) / 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065)
def q11EdgeS003G026082P04LogH2 : Rat := ((48528263853694443773095334865965561328797838180945101624938458253848119392 : Rat) / 239160094496378337089567045170195376548577821262962018588980796617334575585)
def q11EdgeS003G026082P04LogH3 : Rat := ((16922275427675650346153774113538424023111313274655 : Rat) / 116606712887621880002490477559997468263829728358853)
def q11EdgeS003G026082P04LogH4 : Rat := ((4586253490001765511181748 : Rat) / 40609753536161668756836411)
def q11EdgeS003G026082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P04LogP1 : Rat := ((8228739183385442516041 : Rat) / 410199530668299684412489)
def q11EdgeS003G026082P04LogP2 : Rat := ((67712148548182919358229931402178016542313681 : Rat) / 168263654960493333336927096046172392877099175121)
def q11EdgeS003G026082P04LogP3 : Rat := ((557185609949648492877349419808641126022809094085110927344096256921 : Rat) / 69021672293327081411130460366578752250671809888300726865506723410486169)
def q11EdgeS003G026082P04LogP4 : Rat := ((4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761 : Rat) / 28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641)
def q11EdgeS003G026082P04LogP5 : Rat := ((37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201 : Rat) / 11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449)
def q11EdgeS003G026082P04LogP6 : Rat := ((310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241 : Rat) / 4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561)
theorem q11EdgeS003G026082P04LogH6_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 6 0 = q11EdgeS003G026082P04LogH6 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G026082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G026082P04LogH5_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 5 1 = q11EdgeS003G026082P04LogH5 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 410199530668299684412489 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH6)) = q11EdgeS003G026082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 5 0 q11EdgeS003G026082P04LogH6 q11EdgeS003G026082P04LogH5 q11EdgeS003G026082P04LogH6_exact hBridge32
theorem q11EdgeS003G026082P04LogH4_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 4 2 = q11EdgeS003G026082P04LogH4 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH4 = N3.frac (4586253490001765511181748) (40609753536161668756836411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4512194837351296528537379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (1 : Int) * (4512194837351296528537379 : Int) = (8228739183385442516041 : Int) * 410199530668299684412489 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH5) = N3.frac (8228739183385442516041) (4512194837351296528537379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4512194837351296528537379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40609753536161668756836411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4512194837351296528537379 + (8228739183385442516041 : Int) * 9) * (40609753536161668756836411 : Int) = (4586253490001765511181748 : Int) * 9 * 4512194837351296528537379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH5)) = N3.frac (4586253490001765511181748) (40609753536161668756836411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40609753536161668756836411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40609753536161668756836411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4586253490001765511181748 : Int) * 40609753536161668756836411 = (4586253490001765511181748 : Int) * 40609753536161668756836411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH5)) = q11EdgeS003G026082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 4 1 q11EdgeS003G026082P04LogH5 q11EdgeS003G026082P04LogH4 q11EdgeS003G026082P04LogH5_exact hBridge32
theorem q11EdgeS003G026082P04LogH3_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 3 3 = q11EdgeS003G026082P04LogH3 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH3 = N3.frac (16922275427675650346153774113538424023111313274655) (116606712887621880002490477559997468263829728358853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH4 = N3.frac (4586253490001765511181748) (40609753536161668756836411) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40609753536161668756836411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16658101841088840000355782508571066894832818336979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (4586253490001765511181748 : Int) * (16658101841088840000355782508571066894832818336979 : Int) = (37739083798115763685427372138193875468356419668 : Int) * 410199530668299684412489 * 40609753536161668756836411 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH4) = N3.frac (37739083798115763685427372138193875468356419668) (16658101841088840000355782508571066894832818336979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16658101841088840000355782508571066894832818336979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (116606712887621880002490477559997468263829728358853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16658101841088840000355782508571066894832818336979 + (37739083798115763685427372138193875468356419668 : Int) * 7) * (116606712887621880002490477559997468263829728358853 : Int) = (16922275427675650346153774113538424023111313274655 : Int) * 7 * 16658101841088840000355782508571066894832818336979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH4)) = N3.frac (16922275427675650346153774113538424023111313274655) (116606712887621880002490477559997468263829728358853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (116606712887621880002490477559997468263829728358853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (116606712887621880002490477559997468263829728358853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16922275427675650346153774113538424023111313274655 : Int) * 116606712887621880002490477559997468263829728358853 = (16922275427675650346153774113538424023111313274655 : Int) * 116606712887621880002490477559997468263829728358853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH4)) = q11EdgeS003G026082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 3 2 q11EdgeS003G026082P04LogH4 q11EdgeS003G026082P04LogH3 q11EdgeS003G026082P04LogH4_exact hBridge32
theorem q11EdgeS003G026082P04LogH2_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 2 4 = q11EdgeS003G026082P04LogH2 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH2 = N3.frac (48528263853694443773095334865965561328797838180945101624938458253848119392) (239160094496378337089567045170195376548577821262962018588980796617334575585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH3 = N3.frac (16922275427675650346153774113538424023111313274655) (116606712887621880002490477559997468263829728358853) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (116606712887621880002490477559997468263829728358853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47832018899275667417913409034039075309715564252592403717796159323466915117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (16922275427675650346153774113538424023111313274655 : Int) * (47832018899275667417913409034039075309715564252592403717796159323466915117 : Int) = (139248990883755271036385166385297203816454785670539581428459786076240855 : Int) * 410199530668299684412489 * 116606712887621880002490477559997468263829728358853 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH3) = N3.frac (139248990883755271036385166385297203816454785670539581428459786076240855) (47832018899275667417913409034039075309715564252592403717796159323466915117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47832018899275667417913409034039075309715564252592403717796159323466915117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (239160094496378337089567045170195376548577821262962018588980796617334575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47832018899275667417913409034039075309715564252592403717796159323466915117 + (139248990883755271036385166385297203816454785670539581428459786076240855 : Int) * 5) * (239160094496378337089567045170195376548577821262962018588980796617334575585 : Int) = (48528263853694443773095334865965561328797838180945101624938458253848119392 : Int) * 5 * 47832018899275667417913409034039075309715564252592403717796159323466915117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH3)) = N3.frac (48528263853694443773095334865965561328797838180945101624938458253848119392) (239160094496378337089567045170195376548577821262962018588980796617334575585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (239160094496378337089567045170195376548577821262962018588980796617334575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (239160094496378337089567045170195376548577821262962018588980796617334575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48528263853694443773095334865965561328797838180945101624938458253848119392 : Int) * 239160094496378337089567045170195376548577821262962018588980796617334575585 = (48528263853694443773095334865965561328797838180945101624938458253848119392 : Int) * 239160094496378337089567045170195376548577821262962018588980796617334575585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH3)) = q11EdgeS003G026082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 2 3 q11EdgeS003G026082P04LogH3 q11EdgeS003G026082P04LogH2 q11EdgeS003G026082P04LogH3_exact hBridge32
theorem q11EdgeS003G026082P04LogH1_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 1 5 = q11EdgeS003G026082P04LogH1 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH1 = N3.frac (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427) (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH2 = N3.frac (48528263853694443773095334865965561328797838180945101624938458253848119392) (239160094496378337089567045170195376548577821262962018588980796617334575585) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (239160094496378337089567045170195376548577821262962018588980796617334575585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (48528263853694443773095334865965561328797838180945101624938458253848119392 : Int) * (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) = (399326426274562904903929444327200738808165514782665131731353115990660497432959199344728643167072 : Int) * 410199530668299684412489 * 239160094496378337089567045170195376548577821262962018588980796617334575585 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH2) = N3.frac (399326426274562904903929444327200738808165514782665131731353115990660497432959199344728643167072) (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 + (399326426274562904903929444327200738808165514782665131731353115990660497432959199344728643167072 : Int) * 3) * (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) = (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427 : Int) * 3 * 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH2)) = N3.frac (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427) (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427 : Int) * 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 = (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427 : Int) * 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH2)) = q11EdgeS003G026082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 1 4 q11EdgeS003G026082P04LogH2 q11EdgeS003G026082P04LogH1 q11EdgeS003G026082P04LogH2_exact hBridge32
theorem q11EdgeS003G026082P04LogH0_exact : hsum (q11EdgeS003G026082P04LogY ^ 2) 0 6 = q11EdgeS003G026082P04LogH0 := by
  have hBridge1 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt2 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge6 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge8 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G026082P04LogH0 = N3.frac (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292) (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G026082P04LogH1 = N3.frac (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427) (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065) := rfl
  have hInt19 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8228739183385442516041 : Int) * (33100445931941428322341482735134751852205952751907770368279186713794715532399472749883840939327427 : Int) * (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) = (272374936427697701659123900469327902029045849540560595436438182868703577222292501143087836266600168963615545289198756507 : Int) * 410199530668299684412489 * 98103358517000596252312659872422653340193361711375315709643500793412165104899540651617336888481065 := rfl
  have hBridge23 : ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH1) = N3.frac (272374936427697701659123900469327902029045849540560595436438182868703577222292501143087836266600168963615545289198756507) (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 + (272374936427697701659123900469327902029045849540560595436438182868703577222292501143087836266600168963615545289198756507 : Int) * 1) * (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) = (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292 : Int) * 1 * 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH1)) = N3.frac (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292) (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292 : Int) * 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 = (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292 : Int) * 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G026082P04LogY ^ 2) * q11EdgeS003G026082P04LogH1)) = q11EdgeS003G026082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 0 5 q11EdgeS003G026082P04LogH1 q11EdgeS003G026082P04LogH0 q11EdgeS003G026082P04LogH1_exact hBridge32
theorem q11EdgeS003G026082P04LogP0_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P04LogP0 := by
  have hBridge1 : q11EdgeS003G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G026082P04LogP1_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P04LogP1 := by
  have hBridge1 : q11EdgeS003G026082P04LogP1 = N3.frac (8228739183385442516041) (410199530668299684412489) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8228739183385442516041 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 1 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP0 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8228739183385442516041 : Int) * 410199530668299684412489 = (8228739183385442516041 : Int) * 410199530668299684412489 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP0 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 0 q11EdgeS003G026082P04LogP0 q11EdgeS003G026082P04LogP1 q11EdgeS003G026082P04LogP0_exact hBridge19
theorem q11EdgeS003G026082P04LogP2_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P04LogP2 := by
  have hBridge1 : q11EdgeS003G026082P04LogP2 = N3.frac (67712148548182919358229931402178016542313681) (168263654960493333336927096046172392877099175121) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP1 = N3.frac (8228739183385442516041) (410199530668299684412489) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168263654960493333336927096046172392877099175121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8228739183385442516041 : Int) * (8228739183385442516041 : Int) * (168263654960493333336927096046172392877099175121 : Int) = (67712148548182919358229931402178016542313681 : Int) * 410199530668299684412489 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP1 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (67712148548182919358229931402178016542313681) (168263654960493333336927096046172392877099175121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168263654960493333336927096046172392877099175121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168263654960493333336927096046172392877099175121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67712148548182919358229931402178016542313681 : Int) * 168263654960493333336927096046172392877099175121 = (67712148548182919358229931402178016542313681 : Int) * 168263654960493333336927096046172392877099175121 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP1 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 1 q11EdgeS003G026082P04LogP1 q11EdgeS003G026082P04LogP2 q11EdgeS003G026082P04LogP1_exact hBridge19
theorem q11EdgeS003G026082P04LogP3_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P04LogP3 := by
  have hBridge1 : q11EdgeS003G026082P04LogP3 = N3.frac (557185609949648492877349419808641126022809094085110927344096256921) (69021672293327081411130460366578752250671809888300726865506723410486169) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP2 = N3.frac (67712148548182919358229931402178016542313681) (168263654960493333336927096046172392877099175121) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (168263654960493333336927096046172392877099175121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (69021672293327081411130460366578752250671809888300726865506723410486169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67712148548182919358229931402178016542313681 : Int) * (8228739183385442516041 : Int) * (69021672293327081411130460366578752250671809888300726865506723410486169 : Int) = (557185609949648492877349419808641126022809094085110927344096256921 : Int) * 168263654960493333336927096046172392877099175121 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP2 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (557185609949648492877349419808641126022809094085110927344096256921) (69021672293327081411130460366578752250671809888300726865506723410486169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (69021672293327081411130460366578752250671809888300726865506723410486169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (69021672293327081411130460366578752250671809888300726865506723410486169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (557185609949648492877349419808641126022809094085110927344096256921 : Int) * 69021672293327081411130460366578752250671809888300726865506723410486169 = (557185609949648492877349419808641126022809094085110927344096256921 : Int) * 69021672293327081411130460366578752250671809888300726865506723410486169 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP2 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 2 q11EdgeS003G026082P04LogP2 q11EdgeS003G026082P04LogP3 q11EdgeS003G026082P04LogP2_exact hBridge19
theorem q11EdgeS003G026082P04LogP4_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P04LogP4 := by
  have hBridge1 : q11EdgeS003G026082P04LogP4 = N3.frac (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761) (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP3 = N3.frac (557185609949648492877349419808641126022809094085110927344096256921) (69021672293327081411130460366578752250671809888300726865506723410486169) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (69021672293327081411130460366578752250671809888300726865506723410486169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (557185609949648492877349419808641126022809094085110927344096256921 : Int) * (8228739183385442516041 : Int) * (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 : Int) = (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761 : Int) * 69021672293327081411130460366578752250671809888300726865506723410486169 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP3 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761) (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761 : Int) * 28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 = (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761 : Int) * 28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP3 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 3 q11EdgeS003G026082P04LogP3 q11EdgeS003G026082P04LogP4 q11EdgeS003G026082P04LogP3_exact hBridge19
theorem q11EdgeS003G026082P04LogP5_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P04LogP5 := by
  have hBridge1 : q11EdgeS003G026082P04LogP5 = N3.frac (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201) (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP4 = N3.frac (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761) (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4584935061011190233817573342379870823679284344594344721516612039881558842577920599769761 : Int) * (8228739183385442516041 : Int) * (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 : Int) = (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201 : Int) * 28312657580663952742370176009357187111166915356818272932076046405025155874429881861938625364641 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP4 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201) (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201 : Int) * 11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 = (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201 : Int) * 11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP4 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 4 q11EdgeS003G026082P04LogP4 q11EdgeS003G026082P04LogP5 q11EdgeS003G026082P04LogP4_exact hBridge19
theorem q11EdgeS003G026082P04LogP6_exact : (q11EdgeS003G026082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P04LogP6 := by
  have hBridge1 : q11EdgeS003G026082P04LogP6 = N3.frac (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241) (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561) := rfl
  have hBridge2 : q11EdgeS003G026082P04LogP5 = N3.frac (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201) (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449) := rfl
  have hBridge3 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hInt4 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge8 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge10 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge9.trans hBridge8
  have hInt11 : (11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37728234789820505584282346441796250070976158656833469088783674564943992341071085445908718673814443445149236201 : Int) * (8228739183385442516041 : Int) * (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 : Int) = (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241 : Int) * 11613838851560630628899041225763008995948047152362097010663844954150296437794640546217404263400439316663166711479401449 * 410199530668299684412489 := rfl
  have hBridge15 : (q11EdgeS003G026082P04LogP5 * (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241) (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241 : Int) * 4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 = (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241 : Int) * 4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 := rfl
  have hBridge19 : (q11EdgeS003G026082P04LogP5 * (q11EdgeS003G026082P04LogY ^ 2)) = q11EdgeS003G026082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04LogY ^ 2) 5 q11EdgeS003G026082P04LogP5 q11EdgeS003G026082P04LogP6 q11EdgeS003G026082P04LogP5_exact hBridge19
def q11EdgeS003G026082P04LogPositive : QI := ⟨((268922258649 : Rat) / 274877906944), ((1075689034639 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P04LogPositive_exact : logPos q11EdgeS003G026082P04LogArgument q11EdgeS003G026082P04LogK = q11EdgeS003G026082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G026082P04LogArgument q11EdgeS003G026082P04LogK q11EdgeS003G026082P04LogDown q11EdgeS003G026082P04LogUp q11EdgeS003G026082P04LogY q11EdgeS003G026082P04LogH0 q11EdgeS003G026082P04LogP6 q11EdgeS003G026082P04LogPositive
    q11EdgeS003G026082P04LogDown_exact q11EdgeS003G026082P04LogUp_exact q11EdgeS003G026082P04LogY_exact q11EdgeS003G026082P04LogH0_exact q11EdgeS003G026082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04LogDown = N3.frac (365590305123) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G026082P04LogUp = N3.frac (1462361220493) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G026082P04LogY = N3.frac (90712398179) (640468212067) := rfl
  have hBridge7 : q11EdgeS003G026082P04LogH0 = N3.frac (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292) (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785) := rfl
  have hBridge8 : q11EdgeS003G026082P04LogP6 = N3.frac (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241) (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (365590305123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365590305122 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G026082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (640468212067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640468212066 rfl
  have hInt15 : (0 : Int) * 640468212067 ≤ (90712398179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90712398179 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G026082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90712398179 : Int) * (40514326557085282830794301747738154072989029232475226737386660948999480734180721993786393608949122401201488200565324777292 : Int) * (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) = (3675151722600354349807844982985099044899431448434963525555125853888910908023240908846054100927413609010397985657051954098166401351268 : Int) * 640468212067 * 40241951620657585129135177847268826170959983382934666141950222766130777156958429492643305772682522232237872655276126020785 := rfl
  have hBridge21 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0) = N3.frac (3675151722600354349807844982985099044899431448434963525555125853888910908023240908846054100927413609010397985657051954098166401351268) (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3675151722600354349807844982985099044899431448434963525555125853888910908023240908846054100927413609010397985657051954098166401351268 : Int) * (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) = (7350303445200708699615689965970198089798862896869927051110251707777821816046481817692108201854827218020795971314103908196332802702536 : Int) * 1 * 25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) = N3.frac (7350303445200708699615689965970198089798862896869927051110251707777821816046481817692108201854827218020795971314103908196332802702536) (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3051184955735696546172940067301262331206230690641118306289817767999709860955770804338656536121924358386644007198139039794509977108637115438200192418801587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90712398179 : Int) * (310455803934961829581428457587969910257373218189146093218308624126794287114100889461279973387646659783690511073955185561042840400241 : Int) * (3051184955735696546172940067301262331206230690641118306289817767999709860955770804338656536121924358386644007198139039794509977108637115438200192418801587 : Int) = (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 640468212067 * 4763991246167435289793464258433953668087989033371765593659017495820004395059392127754308067927008558288189381353450140073195104527268940296561 := rfl
  have hBridge31 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) = N3.frac (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139) (3051184955735696546172940067301262331206230690641118306289817767999709860955770804338656536121924358386644007198139039794509977108637115438200192418801587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (640468212067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90712398179 : Int) * (90712398179 : Int) * (410199530668299684412489 : Int) = (8228739183385442516041 : Int) * 640468212067 * 640468212067 := rfl
  have hBridge36 : (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) = N3.frac (8228739183385442516041) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G026082P04LogY ^ 2) = (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogY) := pow_two q11EdgeS003G026082P04LogY
  have hBridge38 : (q11EdgeS003G026082P04LogY ^ 2) = N3.frac (8228739183385442516041) (410199530668299684412489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 410199530668299684412489 - (8228739183385442516041 : Int) * 1) * (410199530668299684412489 : Int) = (401970791484914241896448 : Int) * 1 * 410199530668299684412489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2)) = N3.frac (401970791484914241896448) (410199530668299684412489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (3051184955735696546172940067301262331206230690641118306289817767999709860955770804338656536121924358386644007198139039794509977108637115438200192418801587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (410199530668299684412489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2989977169466138024445713277751526856282491111529983520026948547296411663803788881933548633521113593336392217615261295727912174961867773389801188107485184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (401970791484914241896448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 410199530668299684412489 * (2989977169466138024445713277751526856282491111529983520026948547296411663803788881933548633521113593336392217615261295727912174961867773389801188107485184 : Int) = (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 3051184955735696546172940067301262331206230690641118306289817767999709860955770804338656536121924358386644007198139039794509977108637115438200192418801587 * (401970791484914241896448 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))) = N3.frac (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139) (2989977169466138024445713277751526856282491111529983520026948547296411663803788881933548633521113593336392217615261295727912174961867773389801188107485184) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2989977169466138024445713277751526856282491111529983520026948547296411663803788881933548633521113593336392217615261295727912174961867773389801188107485184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * (1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 : Int) = (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 1 * 2989977169466138024445713277751526856282491111529983520026948547296411663803788881933548633521113593336392217615261295727912174961867773389801188107485184 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2)))) = N3.frac (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139) (1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G026082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G026082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G026082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1462361220493 : Int) * 274877906944 - (365590305123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1462361220492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (365590305123 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1462361220492 : Int) = (1 : Int) * 1099511627776 * (365590305123 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) / q11EdgeS003G026082P04LogDown) = N3.frac (1) (1462361220492) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7350303445200708699615689965970198089798862896869927051110251707777821816046481817692108201854827218020795971314103908196332802702536 : Int) * 1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 - (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595) * (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) = (492434548887742812065665044259586773329684793732746178946445992911038570835668844383419580671746256535794462774322879006807826398142427810006490491283383143 : Int) * 25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 * 1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) = N3.frac (492434548887742812065665044259586773329684793732746178946445992911038570835668844383419580671746256535794462774322879006807826398142427810006490491283383143) (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G026082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((492434548887742812065665044259586773329684793732746178946445992911038570835668844383419580671746256535794462774322879006807826398142427810006490491283383143 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) * (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Int) = (161104199919577798589783132927415535875840989920856534884729378266981734700393886963367635272887384629312232802034101903047170155180183261660388025178258280402851460931767 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogK : Rat) * L2.lo)) = N3.frac (161104199919577798589783132927415535875840989920856534884729378266981734700393886963367635272887384629312232802034101903047170155180183261660388025178258280402851460931767) (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7350303445200708699615689965970198089798862896869927051110251707777821816046481817692108201854827218020795971314103908196332802702536 : Int) * 1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 + (28162190503529812504156879148321740419537735738984465744021463484699409555516768690389693748938727322057479650644631709015149648863809319561139 : Int) * 25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595) * (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) = (492434548952797472128818911144189164162308014101878348503500108779728151485324480456663316346546449095842922888275656999796925645967423498881890019469614233 : Int) * 25773690804569276570479054665794331096820558234272195823408419999536137929218370764997539978006354944501368047768330266722344229812595 * 1494988584733069012222856638875763428141245555764991760013474273648205831901894440966774316760556796668196108807630647863956087480933886694900594053742592 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) = N3.frac (492434548952797472128818911144189164162308014101878348503500108779728151485324480456663316346546449095842922888275656999796925645967423498881890019469614233) (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1462361220492 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((492434548952797472128818911144189164162308014101878348503500108779728151485324480456663316346546449095842922888275656999796925645967423498881890019469614233 : Int) * 1462361220492 + (1 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) * (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) = (492434548953978241825915881493379421003295564629057442980264509712247052340247574297475455709512496410253481328454870554916118651621817371729883659297807513 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 * 1462361220492 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) / q11EdgeS003G026082P04LogDown)) = N3.frac (492434548953978241825915881493379421003295564629057442980264509712247052340247574297475455709512496410253481328454870554916118651621817371729883659297807513) (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G026082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((492434548953978241825915881493379421003295564629057442980264509712247052340247574297475455709512496410253481328454870554916118651621817371729883659297807513 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760) * (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Int) = (161104199925894501409795945451177222428148898008988703730222852790346473831119203268539559174789862652247684585213426496425242775491176738528661040110404639763795272933193 : Int) * 1726711815366694709117399417901506759503138616908565482815562786063677735846688079316624335858443100151766505672813398282869281040478639132610186132072693760 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) / q11EdgeS003G026082P04LogDown)) + ((q11EdgeS003G026082P04LogK : Rat) * L2.hi)) = N3.frac (161104199925894501409795945451177222428148898008988703730222852790346473831119203268539559174789862652247684585213426496425242775491176738528661040110404639763795272933193) (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1075689034596 : Int) * 164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 ≤ (161104199919577798589783132927415535875840989920856534884729378266981734700393886963367635272887384629312232802034101903047170155180183261660388025178258280402851460931767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29819678346097004503616841677421627657150970970909903205745912138744001365654517201818293848686906286812092645108110680163668085034611202255522241393850841026803837960192 rfl
  have hInt114 : (161104199919577798589783132927415535875840989920856534884729378266981734700393886963367635272887384629312232802034101903047170155180183261660388025178258280402851460931767 : Int) * 1099511627776 < ((1075689034596 : Int)+1) * 164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134852392668945749585490616237074485118950963167251325242698720016071456535984284307716955466426456993652700147480447353099469831575976788754207728782149158973196162039807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogK : Rat) * L2.lo))) = N3.frac (1075689034596) 1099511627776 := root129_rdn_cert (1075689034596 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1075689034639 : Int)-1) * 164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 < (161104199925894501409795945451177222428148898008988703730222852790346473831119203268539559174789862652247684585213426496425242775491176738528661040110404639763795272933193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58880895523838379938234269099742282600466771905943123541821427821890555728880870715732776819750500408751795529782610626789912686542580957866261264425436694389229531168767 rfl
  have hInt118 : (161104199925894501409795945451177222428148898008988703730222852790346473831119203268539559174789862652247684585213426496425242775491176738528661040110404639763795272933193 : Int) * 1099511627776 ≤ (1075689034639 : Int) * 164672071015042754089107457914496112776101934138161228448444632154815457901638801509535249315113363280464792792588558033263137916610587991009729970176000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105791175491204374150873188814753830175635162232218104906623204332924902172757930793802472495362862871712997262805947406473225230068007033143468705750563305610770468831232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) / q11EdgeS003G026082P04LogDown)) + ((q11EdgeS003G026082P04LogK : Rat) * L2.hi))) = N3.frac (1075689034639) 1099511627776 := root129_rup_cert (1075689034639 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G026082P04LogPositive.lo = N3.frac (268922258649) (274877906944) := rfl
  have hBridge121 : q11EdgeS003G026082P04LogPositive.hi = N3.frac (1075689034639) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1075689034596 : Int) * 274877906944 = (268922258649 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) - ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogK : Rat) * L2.lo))) = q11EdgeS003G026082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1075689034639 : Int) * 1099511627776 = (1075689034639 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogH0)) + ((2 : Rat) * ((q11EdgeS003G026082P04LogY * q11EdgeS003G026082P04LogP6) / ((1 : Rat) - (q11EdgeS003G026082P04LogY ^ 2))))) + ((q11EdgeS003G026082P04LogUp - q11EdgeS003G026082P04LogDown) / q11EdgeS003G026082P04LogDown)) + ((q11EdgeS003G026082P04LogK : Rat) * L2.hi))) = q11EdgeS003G026082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G026082P04LogValue : QI := ⟨((268922258649 : Rat) / 274877906944), ((1075689034639 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G026082P04LogValue_exact : logI q11EdgeS003G026082P04LogArgument = q11EdgeS003G026082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G026082P04LogArgument q11EdgeS003G026082P04LogK q11EdgeS003G026082P04LogPositive q11EdgeS003G026082P04LogValue q11EdgeS003G026082P04LogK_exact q11EdgeS003G026082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04LogArgument = N3.frac (273937671589238752152766870051455265379081) (102983329623854696771278350610002025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (102983329623854696771278350610002025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102983329623854696771278350610002024999999 rfl
  have hInt7 : (0 : Int) * 102983329623854696771278350610002025000000 < (273937671589238752152766870051455265379081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273937671589238752152766870051455265379080 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G026082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P04LogPositive.lo = N3.frac (268922258649) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G026082P04LogPositive.hi = N3.frac (1075689034639) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G026082P04LogValue.lo = N3.frac (268922258649) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G026082P04LogValue.hi = N3.frac (1075689034639) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (268922258649 : Int) * 274877906944 = (268922258649 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G026082P04LogPositive.lo = q11EdgeS003G026082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1075689034639 : Int) * 1099511627776 = (1075689034639 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G026082P04LogPositive.hi = q11EdgeS003G026082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G026082P04AtanMagnitude : Rat := ((510054175605323184259 : Rat) / 117398507387500000000)
def q11EdgeS003G026082P04AtanReduced : Rat := ((117398507387500000000 : Rat) / 510054175605323184259)
def q11EdgeS003G026082P04AtanRatio : Rat := ((-40460146055323184259 : Rat) / 2157615209808792737036)
def q11EdgeS003G026082P04AtanDown : Rat := ((-20618320101 : Rat) / 1099511627776)
def q11EdgeS003G026082P04AtanUp : Rat := ((-5154580025 : Rat) / 274877906944)
def q11EdgeS003G026082P04AtanIndex : Nat := 1
theorem q11EdgeS003G026082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G026082P04AtanArgument = q11EdgeS003G026082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G026082P04AtanArgument = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (0 : Int) * 117398507387500000000 ≤ (510054175605323184259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510054175605323184259 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G026082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G026082P04AtanMagnitude = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (510054175605323184259 : Int) * 117398507387500000000 = (510054175605323184259 : Int) * 117398507387500000000 := rfl
  have hBridge11 : q11EdgeS003G026082P04AtanArgument = q11EdgeS003G026082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G026082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G026082P04AtanMagnitude = q11EdgeS003G026082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G026082P04AtanMagnitude = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt5 : (1 : Int) * 117398507387500000000 < (510054175605323184259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392655668217823184258 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (117398507387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 117398507387500000000 * (510054175605323184259 : Int) = (117398507387500000000 : Int) * 1 * (510054175605323184259 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G026082P04AtanMagnitude) = N3.frac (117398507387500000000) (510054175605323184259) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G026082P04AtanReduced = N3.frac (117398507387500000000) (510054175605323184259) := rfl
  have hInt14 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (117398507387500000000 : Int) * 510054175605323184259 = (117398507387500000000 : Int) * 510054175605323184259 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G026082P04AtanMagnitude) = q11EdgeS003G026082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G026082P04AtanIndex_exact : atIdx q11EdgeS003G026082P04AtanReduced = q11EdgeS003G026082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G026082P04AtanReduced = N3.frac (117398507387500000000) (510054175605323184259) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (510054175605323184259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510054175605323184258 rfl
  have hInt12 : (1 : Int) * 510054175605323184259 ≤ (117398507387500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429133883494676815741 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G026082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (510054175605323184259 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 510054175605323184258 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (117398507387500000000 : Int) * 8 < (3 : Int) * 510054175605323184259 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 590974467715969552776 rfl
  have hBridge25 : q11EdgeS003G026082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G026082P04AtanIndex]
theorem q11EdgeS003G026082P04AtanRatio_exact : (q11EdgeS003G026082P04AtanReduced - (q11EdgeS003G026082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G026082P04AtanReduced * ((q11EdgeS003G026082P04AtanIndex : Rat) / 4)) = q11EdgeS003G026082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G026082P04AtanReduced = N3.frac (117398507387500000000) (510054175605323184259) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G026082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G026082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G026082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2040216702421292737036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((117398507387500000000 : Int) * 4 - (1 : Int) * 510054175605323184259) * (2040216702421292737036 : Int) = (-40460146055323184259 : Int) * 510054175605323184259 * 4 := rfl
  have hBridge16 : (q11EdgeS003G026082P04AtanReduced - ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-40460146055323184259) (2040216702421292737036) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (117398507387500000000 : Int) * (1 : Int) * (510054175605323184259 : Int) = (29349626846875000000 : Int) * 510054175605323184259 * 4 := rfl
  have hBridge22 : (q11EdgeS003G026082P04AtanReduced * ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (29349626846875000000) (510054175605323184259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 510054175605323184259 + (29349626846875000000 : Int) * 1) * (510054175605323184259 : Int) = (539403802452198184259 : Int) * 1 * 510054175605323184259 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G026082P04AtanReduced * ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (539403802452198184259) (510054175605323184259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2040216702421292737036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (510054175605323184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2157615209808792737036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (539403802452198184259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-40460146055323184259 : Int) * 510054175605323184259 * (2157615209808792737036 : Int) = (-40460146055323184259 : Int) * 2040216702421292737036 * (539403802452198184259 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G026082P04AtanReduced - ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P04AtanReduced * ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-40460146055323184259) (2157615209808792737036) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G026082P04AtanRatio = N3.frac (-40460146055323184259) (2157615209808792737036) := rfl
  have hInt35 : (2157615209808792737036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2157615209808792737036 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-40460146055323184259 : Int) * 2157615209808792737036 = (-40460146055323184259 : Int) * 2157615209808792737036 := rfl
  have hBridge38 : ((q11EdgeS003G026082P04AtanReduced - ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G026082P04AtanReduced * ((q11EdgeS003G026082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G026082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G026082P04AtanDown_exact : rdn q11EdgeS003G026082P04AtanRatio = q11EdgeS003G026082P04AtanDown := by
  have hBridge1 : q11EdgeS003G026082P04AtanRatio = N3.frac (-40460146055323184259) (2157615209808792737036) := rfl
  have hInt2 : 0 < (2157615209808792737036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20618320101 : Int) * 2157615209808792737036 ≤ (-40460146055323184259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1280863982207495582652 rfl
  have hInt4 : (-40460146055323184259 : Int) * 1099511627776 < ((-20618320101 : Int)+1) * 2157615209808792737036 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876751227601297154383 rfl
  have hBridge5 : (rdn q11EdgeS003G026082P04AtanRatio) = N3.frac (-20618320101) 1099511627776 := root129_rdn_cert (-20618320101 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20618320101 : Int) * 1099511627776 = (-20618320101 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G026082P04AtanRatio) = q11EdgeS003G026082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G026082P04AtanUp_exact : rup q11EdgeS003G026082P04AtanRatio = q11EdgeS003G026082P04AtanUp := by
  have hBridge1 : q11EdgeS003G026082P04AtanRatio = N3.frac (-40460146055323184259) (2157615209808792737036) := rfl
  have hInt2 : 0 < (2157615209808792737036 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20618320100 : Int)-1) * 2157615209808792737036 < (-40460146055323184259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1280863982207495582651 rfl
  have hInt4 : (-40460146055323184259 : Int) * 1099511627776 ≤ (-20618320100 : Int) * 2157615209808792737036 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 876751227601297154384 rfl
  have hBridge5 : (rup q11EdgeS003G026082P04AtanRatio) = N3.frac (-20618320100) 1099511627776 := root129_rup_cert (-20618320100 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G026082P04AtanUp = N3.frac (-5154580025) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20618320100 : Int) * 274877906944 = (-5154580025 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G026082P04AtanRatio) = q11EdgeS003G026082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G026082P04AtanH0 : Rat := ((994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G026082P04AtanH1 : Rat := ((822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G026082P04AtanH2 : Rat := ((136013061476637872502385027851732323276526582415628772565671559488425916677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G026082P04AtanH3 : Rat := ((16072122296365784126049945376119122211317827768215 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G026082P04AtanH4 : Rat := ((13294357979646835215916127 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G026082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G026082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G026082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G026082P04AtanP1 : Rat := ((425115123787300650201 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G026082P04AtanP2 : Rat := ((180722868472691955116198493252917361340401 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G026082P04AtanP3 : Rat := ((76828024601964494495073381827393616420458366107741968190070601 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G026082P04AtanP4 : Rat := ((32660755188997915841691014347465960717912909785255419894459304098776966319394840801 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G026082P04AtanP5 : Rat := ((13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G026082P04AtanP6 : Rat := ((5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G026082P04AtanH6_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 6 0 = q11EdgeS003G026082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G026082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G026082P04AtanH5_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 5 1 = q11EdgeS003G026082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-425115123787300650201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH6)) = q11EdgeS003G026082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 5 0 q11EdgeS003G026082P04AtanH6 q11EdgeS003G026082P04AtanH5 q11EdgeS003G026082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_59584a06a9f10b61 : q11EdgeS003G026082P04AtanH4 = N3.frac (13294357979646835215916127) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanH4_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 4 2 = q11EdgeS003G026082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH4 = N3.frac (13294357979646835215916127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59584a06a9f10b61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-425115123787300650201 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-425115123787300650201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH5) = N3.frac (-425115123787300650201) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-425115123787300650201 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294357979646835215916127 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH5)) = N3.frac (13294357979646835215916127) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294357979646835215916127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294357979646835215916127 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH5)) = q11EdgeS003G026082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 4 1 q11EdgeS003G026082P04AtanH5 q11EdgeS003G026082P04AtanH4 q11EdgeS003G026082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dab3e903700b7f31 : q11EdgeS003G026082P04AtanH3 = N3.frac (16072122296365784126049945376119122211317827768215) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanH3_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 3 3 = q11EdgeS003G026082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH3 = N3.frac (16072122296365784126049945376119122211317827768215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dab3e903700b7f31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH4 = N3.frac (13294357979646835215916127) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_59584a06a9f10b61
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-425115123787300650201 : Int) * (13294357979646835215916127 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-627959182021139170083969108570143556775743503 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH4) = N3.frac (-627959182021139170083969108570143556775743503) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-627959182021139170083969108570143556775743503 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072122296365784126049945376119122211317827768215 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH4)) = N3.frac (16072122296365784126049945376119122211317827768215) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072122296365784126049945376119122211317827768215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072122296365784126049945376119122211317827768215 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH4)) = q11EdgeS003G026082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 3 2 q11EdgeS003G026082P04AtanH4 q11EdgeS003G026082P04AtanH3 q11EdgeS003G026082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_39a613a3f8e3120d : q11EdgeS003G026082P04AtanH2 = N3.frac (136013061476637872502385027851732323276526582415628772565671559488425916677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanH2_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 2 4 = q11EdgeS003G026082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH2 = N3.frac (136013061476637872502385027851732323276526582415628772565671559488425916677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_39a613a3f8e3120d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH3 = N3.frac (16072122296365784126049945376119122211317827768215) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dab3e903700b7f31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-425115123787300650201 : Int) * (16072122296365784126049945376119122211317827768215 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6832502259544175105775941094480488437935528758777441938423602221161215 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH3) = N3.frac (-6832502259544175105775941094480488437935528758777441938423602221161215) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6832502259544175105775941094480488437935528758777441938423602221161215 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136013061476637872502385027851732323276526582415628772565671559488425916677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH3)) = N3.frac (136013061476637872502385027851732323276526582415628772565671559488425916677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136013061476637872502385027851732323276526582415628772565671559488425916677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136013061476637872502385027851732323276526582415628772565671559488425916677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH3)) = q11EdgeS003G026082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 2 3 q11EdgeS003G026082P04AtanH3 q11EdgeS003G026082P04AtanH2 q11EdgeS003G026082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a4ddffff52507bd : q11EdgeS003G026082P04AtanH1 = N3.frac (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanH1_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 1 5 = q11EdgeS003G026082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH1 = N3.frac (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a4ddffff52507bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH2 = N3.frac (136013061476637872502385027851732323276526582415628772565671559488425916677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_39a613a3f8e3120d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-425115123787300650201 : Int) * (136013061476637872502385027851732323276526582415628772565671559488425916677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-57821209466330642531695311101096683723692713436207367828279436454720770401981981404821549302077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH2) = N3.frac (-57821209466330642531695311101096683723692713436207367828279436454720770401981981404821549302077) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-57821209466330642531695311101096683723692713436207367828279436454720770401981981404821549302077 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH2)) = N3.frac (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH2)) = q11EdgeS003G026082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 1 4 q11EdgeS003G026082P04AtanH2 q11EdgeS003G026082P04AtanH1 q11EdgeS003G026082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8b9082ecf7803451 : q11EdgeS003G026082P04AtanH0 = N3.frac (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanH0_exact : hsum (-q11EdgeS003G026082P04AtanDown ^ 2) 0 6 = q11EdgeS003G026082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge8 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (-425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G026082P04AtanH0 = N3.frac (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b9082ecf7803451
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G026082P04AtanH1 = N3.frac (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a4ddffff52507bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-425115123787300650201 : Int) * (822181545201151389794488270941974274070870162967002694326126180702190432114340665814625938822675529 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-116507269787940532644744728847530043621052760255119483265851528657936635842038142720076052851287479223539186474717210443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH1) = N3.frac (-116507269787940532644744728847530043621052760255119483265851528657936635842038142720076052851287479223539186474717210443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-116507269787940532644744728847530043621052760255119483265851528657936635842038142720076052851287479223539186474717210443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH1)) = N3.frac (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G026082P04AtanDown ^ 2)) * q11EdgeS003G026082P04AtanH1)) = q11EdgeS003G026082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G026082P04AtanDown ^ 2) 0 5 q11EdgeS003G026082P04AtanH1 q11EdgeS003G026082P04AtanH0 q11EdgeS003G026082P04AtanH1_exact hBridge33
theorem q11EdgeS003G026082P04AtanP0_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G026082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G026082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_46b730d3e11347fa : q11EdgeS003G026082P04AtanP1 = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP1_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G026082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP1 = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46b730d3e11347fa
  have hBridge2 : q11EdgeS003G026082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP0 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425115123787300650201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (425115123787300650201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP0 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 0 q11EdgeS003G026082P04AtanP0 q11EdgeS003G026082P04AtanP1 q11EdgeS003G026082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_29c74a6643b94362 : q11EdgeS003G026082P04AtanP2 = N3.frac (180722868472691955116198493252917361340401) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP2_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G026082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP2 = N3.frac (180722868472691955116198493252917361340401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29c74a6643b94362
  have hBridge2 : q11EdgeS003G026082P04AtanP1 = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_46b730d3e11347fa
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425115123787300650201 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (180722868472691955116198493252917361340401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP1 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (180722868472691955116198493252917361340401) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180722868472691955116198493252917361340401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (180722868472691955116198493252917361340401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP1 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 1 q11EdgeS003G026082P04AtanP1 q11EdgeS003G026082P04AtanP2 q11EdgeS003G026082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d00d0ff9d444042 : q11EdgeS003G026082P04AtanP3 = N3.frac (76828024601964494495073381827393616420458366107741968190070601) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP3_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G026082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP3 = N3.frac (76828024601964494495073381827393616420458366107741968190070601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d00d0ff9d444042
  have hBridge2 : q11EdgeS003G026082P04AtanP2 = N3.frac (180722868472691955116198493252917361340401) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_29c74a6643b94362
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180722868472691955116198493252917361340401 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (76828024601964494495073381827393616420458366107741968190070601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP2 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (76828024601964494495073381827393616420458366107741968190070601) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (76828024601964494495073381827393616420458366107741968190070601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (76828024601964494495073381827393616420458366107741968190070601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP2 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 2 q11EdgeS003G026082P04AtanP2 q11EdgeS003G026082P04AtanP3 q11EdgeS003G026082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_095ec22bf8bfc59c : q11EdgeS003G026082P04AtanP4 = N3.frac (32660755188997915841691014347465960717912909785255419894459304098776966319394840801) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP4_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G026082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP4 = N3.frac (32660755188997915841691014347465960717912909785255419894459304098776966319394840801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_095ec22bf8bfc59c
  have hBridge2 : q11EdgeS003G026082P04AtanP3 = N3.frac (76828024601964494495073381827393616420458366107741968190070601) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d00d0ff9d444042
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (76828024601964494495073381827393616420458366107741968190070601 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (32660755188997915841691014347465960717912909785255419894459304098776966319394840801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP3 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (32660755188997915841691014347465960717912909785255419894459304098776966319394840801) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32660755188997915841691014347465960717912909785255419894459304098776966319394840801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (32660755188997915841691014347465960717912909785255419894459304098776966319394840801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP3 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 3 q11EdgeS003G026082P04AtanP3 q11EdgeS003G026082P04AtanP4 q11EdgeS003G026082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6f67606f53e154fb : q11EdgeS003G026082P04AtanP5 = N3.frac (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP5_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G026082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP5 = N3.frac (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f67606f53e154fb
  have hBridge2 : q11EdgeS003G026082P04AtanP4 = N3.frac (32660755188997915841691014347465960717912909785255419894459304098776966319394840801) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_095ec22bf8bfc59c
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32660755188997915841691014347465960717912909785255419894459304098776966319394840801 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP4 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP4 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 4 q11EdgeS003G026082P04AtanP4 q11EdgeS003G026082P04AtanP5 q11EdgeS003G026082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_98e3a5badbb68200 : q11EdgeS003G026082P04AtanP6 = N3.frac (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanP6_exact : (q11EdgeS003G026082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G026082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G026082P04AtanP6 = N3.frac (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98e3a5badbb68200
  have hBridge2 : q11EdgeS003G026082P04AtanP5 = N3.frac (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6f67606f53e154fb
  have hBridge3 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-20618320101 : Int) * (-20618320101 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (425115123787300650201 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G026082P04AtanDown ^ 2) = (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanDown) := pow_two q11EdgeS003G026082P04AtanDown
  have hBridge10 : (q11EdgeS003G026082P04AtanDown ^ 2) = N3.frac (425115123787300650201) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13884580985157571036137867876114970408007885556574720036473161446213055100737484944824369522472183651001 : Int) * (425115123787300650201 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G026082P04AtanP5 * (q11EdgeS003G026082P04AtanDown ^ 2)) = N3.frac (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G026082P04AtanP5 * (q11EdgeS003G026082P04AtanDown ^ 2)) = q11EdgeS003G026082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G026082P04AtanDown ^ 2) 5 q11EdgeS003G026082P04AtanP5 q11EdgeS003G026082P04AtanP6 q11EdgeS003G026082P04AtanP5_exact hBridge19
def q11EdgeS003G026082P04AtanSeries : QI := ⟨((-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781 : Rat) / (5005 * 2 ^ 520)), ((-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G026082P04AtanShifted : QI := ⟨((370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211 : Rat) / (477313995361328125 * 2 ^ 520)), ((370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P04AtanPositive : QI := ⟨((2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Rat) / (477313995361328125 * 2 ^ 520)), ((2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G026082P04AtanValue : QI := ⟨((1478367841333 : Rat) / 1099511627776), ((1478367841335 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4b1ab190346cd222 : q11EdgeS003G026082P04AtanSeries.lo = N3.frac (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_92e366dab9bd43b5 : q11EdgeS003G026082P04AtanSeries.hi = N3.frac (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanSeries_exact : atser q11EdgeS003G026082P04AtanRatio = q11EdgeS003G026082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G026082P04AtanRatio q11EdgeS003G026082P04AtanDown q11EdgeS003G026082P04AtanUp q11EdgeS003G026082P04AtanH0 q11EdgeS003G026082P04AtanP6 q11EdgeS003G026082P04AtanSeries
    q11EdgeS003G026082P04AtanDown_exact q11EdgeS003G026082P04AtanUp_exact q11EdgeS003G026082P04AtanH0_exact q11EdgeS003G026082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04AtanDown = N3.frac (-20618320101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G026082P04AtanUp = N3.frac (-5154580025) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G026082P04AtanH0 = N3.frac (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8b9082ecf7803451
  have hBridge7 : q11EdgeS003G026082P04AtanP6 = N3.frac (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_98e3a5badbb68200
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-20618320101 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20618320100 rfl
  have hBridge11 : q11EdgeS003G026082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-20618320101 : Int) * (994049695793671866484884136492312041573315677478995932956538000739491397840641821789693384960001777623599182023033067739317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-20495634824175599793343474804095464998735442298183614849775035820017408352614293268947694913747535732572387026672660545557254329111017 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) = N3.frac (-20495634824175599793343474804095464998735442298183614849775035820017408352614293268947694913747535732572387026672660545557254329111017) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G026082P04AtanDown) = N3.frac (20618320101) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-20618320101) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (20618320101 : Int) * (5902545364240061622791983954301553053884779573407668122822326369560583244845377073014921514616888351666117257492369364501201 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) = N3.frac (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat)) = N3.frac (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-20495634824175599793343474804095464998735442298183614849775035820017408352614293268947694913747535732572387026672660545557254329111017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) - (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat))) = N3.frac (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-20495634824175599793343474804095464998735442298183614849775035820017408352614293268947694913747535732572387026672660545557254329111017 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (121700569730575229146690642506645176746430486816345528724324508637093328054479242741468100937762754415230262290777912122211708416941301 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-322110127668402100261553752760610284746282223906682971394990972886246370578104738456789133764572713010988163258548236323521639770567748804831233651874851632011 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) + (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat))) = N3.frac (-322110127668402100261553752760610284746282223906682971394990972886246370578104738456789133764572713010988163258548236323521639770567748804831233651874851632011) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-5154580025 : Int) * 1099511627776 - (-20618320101 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G026082P04AtanUp - q11EdgeS003G026082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-322110127668402100261553752760610284746282223906682971394990972886246370578104738456789133764572713010988163258548236323521639770567748804831233651874851632011 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) + (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P04AtanUp - q11EdgeS003G026082P04AtanDown)) = N3.frac (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G026082P04AtanSeries.lo = N3.frac (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1ab190346cd222
  have hBridge53 : q11EdgeS003G026082P04AtanSeries.hi = N3.frac (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e366dab9bd43b5
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) - (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat))) = q11EdgeS003G026082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G026082P04AtanDown * q11EdgeS003G026082P04AtanH0) + (((-q11EdgeS003G026082P04AtanDown) * q11EdgeS003G026082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G026082P04AtanUp - q11EdgeS003G026082P04AtanDown)) = q11EdgeS003G026082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_039b2256ccdcba8d : q11EdgeS003G026082P04AtanShifted.lo = N3.frac (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cc9846972e421255 : q11EdgeS003G026082P04AtanShifted.hi = N3.frac (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanShifted_exact : atanS q11EdgeS003G026082P04AtanReduced = q11EdgeS003G026082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G026082P04AtanReduced q11EdgeS003G026082P04AtanRatio q11EdgeS003G026082P04AtanIndex q11EdgeS003G026082P04AtanSeries q11EdgeS003G026082P04AtanShifted
    q11EdgeS003G026082P04AtanIndex_exact q11EdgeS003G026082P04AtanRatio_exact q11EdgeS003G026082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G026082P04AtanSeries.lo = N3.frac (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b1ab190346cd222
  have hBridge9 : q11EdgeS003G026082P04AtanSeries.hi = N3.frac (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_92e366dab9bd43b5
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-322110127668402100261647462199302827672725175701413088181085724361094956635222468328439695627174662027899093696270313644421367072531647797165336667355896433781 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G026082P04AtanSeries.lo) = N3.frac (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-322110127652777748767222211642545390611167426546411237690952792276196289995179752903996206835870580965155385942893302533258999622976031686556395783916869301131 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G026082P04AtanSeries.hi) = N3.frac (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G026082P04AtanShifted.lo = N3.frac (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039b2256ccdcba8d
  have hBridge21 : q11EdgeS003G026082P04AtanShifted.hi = N3.frac (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc9846972e421255
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G026082P04AtanSeries.lo) = q11EdgeS003G026082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G026082P04AtanSeries.hi) = q11EdgeS003G026082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G026082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0d0c5bf2be0f3258 : q11EdgeS003G026082P04AtanPositive.lo = N3.frac (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_defa49b25faadb2f : q11EdgeS003G026082P04AtanPositive.hi = N3.frac (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G026082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G026082P04AtanPositive_exact : atanP q11EdgeS003G026082P04AtanMagnitude = q11EdgeS003G026082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G026082P04AtanMagnitude q11EdgeS003G026082P04AtanReduced q11EdgeS003G026082P04AtanShifted q11EdgeS003G026082P04AtanPositive
    q11EdgeS003G026082P04AtanReduced_exact q11EdgeS003G026082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04AtanMagnitude = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (1 : Int) * 117398507387500000000 < (510054175605323184259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392655668217823184258 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G026082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G026082P04AtanShifted.lo = N3.frac (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_039b2256ccdcba8d
  have hBridge24 : q11EdgeS003G026082P04AtanShifted.hi = N3.frac (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cc9846972e421255
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (370637567355042945026014224865311365197382363582424685935938325937777361656627518748191075965597541447312995004609789472886029832865173789251178010195556216452260958443892837 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P04AtanShifted.hi) = N3.frac (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (370637567353552890749663863723561874584871476183284878850656338198012584452680260272156231335908386860176047491517024507940834111422953310708398427849821721772625623323021211 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P04AtanShifted.lo) = N3.frac (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G026082P04AtanPositive.lo = N3.frac (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d0c5bf2be0f3258
  have hBridge46 : q11EdgeS003G026082P04AtanPositive.hi = N3.frac (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_defa49b25faadb2f
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G026082P04AtanShifted.hi) = q11EdgeS003G026082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G026082P04AtanShifted.lo) = q11EdgeS003G026082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G026082P04AtanValue_exact : atanI q11EdgeS003G026082P04AtanArgument = q11EdgeS003G026082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G026082P04AtanArgument q11EdgeS003G026082P04AtanMagnitude q11EdgeS003G026082P04AtanPositive q11EdgeS003G026082P04AtanValue
    q11EdgeS003G026082P04AtanMagnitude_exact q11EdgeS003G026082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04AtanArgument = N3.frac (510054175605323184259) (117398507387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (117398507387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 117398507387499999999 rfl
  have hInt7 : (0 : Int) * 117398507387500000000 ≤ (510054175605323184259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510054175605323184259 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G026082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G026082P04AtanPositive.lo = N3.frac (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d0c5bf2be0f3258
  have hBridge10 : q11EdgeS003G026082P04AtanPositive.hi = N3.frac (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_defa49b25faadb2f
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1478367841333 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 885758135002770183444435197115594442630124465997752296034844500245234492145966037978257880489774796095466884722492524507075089992587957062667633246895902230328577462766665728 rfl
  have hInt13 : (2202848319140567824970982289341955130016999060187789376051593043692513433252783775986098473778834386495651096772929443239361660773771725700427018876317215355046063456238997403 : Int) * 1099511627776 < ((1478367841333 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 752573864249248822497166246146618933054304878046801631101542829486880472954573576740818800719340234558551900683351291033038146908627682160523294811586785769671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G026082P04AtanPositive.lo) = N3.frac (1478367841333) 1099511627776 := root129_rdn_cert (1478367841333 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1478367841335 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 885758147622151913628753208020756234083487113947348391460539536842860282852010364648274212655621610573938674026266098369117189822488525519112259821326920579257458715938258943 rfl
  have hInt17 : (2202848319142057879255524310479964715659217954803240250015297178152500980092412971110793893234026239156383427692067783357576950422243165256670364643169028045841653431652282469 : Int) * 1099511627776 ≤ (1478367841335 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 752573851629867092312848235241457141600942230097205535675847792889254682248529250070802468553493420080080111379577717170996047078727113704078668237155767420742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G026082P04AtanPositive.hi) = N3.frac (1478367841335) 1099511627776 := root129_rup_cert (1478367841335 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G026082P04AtanValue.lo = N3.frac (1478367841333) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G026082P04AtanValue.hi = N3.frac (1478367841335) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478367841333 : Int) * 1099511627776 = (1478367841333 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G026082P04AtanPositive.lo) = q11EdgeS003G026082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478367841335 : Int) * 1099511627776 = (1478367841335 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G026082P04AtanPositive.hi) = q11EdgeS003G026082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G026082P04 : EV := ⟨⟨((-351881902703 : Rat) / 1099511627776), ((-351881902667 : Rat) / 1099511627776)⟩, ⟨((268922258649 : Rat) / 549755813888), ((1075689034639 : Rat) / 2199023255552)⟩, ⟨((1478367841333 : Rat) / 1099511627776), ((1478367841335 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G026082P04AtU_exact : edge q11EdgeS003G026082P04U q11EdgeS003G026082Y = q11EdgeS003G026082P04 := by
  refine q11Edge082_exact q11EdgeS003G026082P04U q11EdgeS003G026082Y q11EdgeS003G026082P04LogArgument q11EdgeS003G026082P04AtanArgument q11EdgeS003G026082P04LogValue q11EdgeS003G026082P04AtanValue q11EdgeS003G026082P04
    q11EdgeS003G026082P04LogArgument_exact q11EdgeS003G026082P04AtanArgument_exact q11EdgeS003G026082P04LogValue_exact q11EdgeS003G026082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G026082P04U = N3.frac (510054175605323184259) (320910158181156205000) := rfl
  have hBridge5 : q11EdgeS003G026082Y = N3.frac (23479701477500000) (64182031636231241) := rfl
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
  have hInt17 : 0 < (320910158181156205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 320910158181156204999 rfl
  have hInt18 : (0 : Int) * 320910158181156205000 ≤ (510054175605323184259 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 510054175605323184259 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G026082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (64182031636231241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64182031636231240 rfl
  have hInt22 : (0 : Int) * 64182031636231241 ≤ (23479701477500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23479701477500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G026082P04LogValue.lo = N3.frac (268922258649) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G026082P04LogValue.hi = N3.frac (1075689034639) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (268922258649 : Int) * (549755813888 : Int) = (268922258649 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) = N3.frac (268922258649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1075689034639 : Int) * (2199023255552 : Int) = (1075689034639 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) = N3.frac (1075689034639) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G026082P04AtanValue.lo = N3.frac (1478367841333) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G026082P04AtanValue.hi = N3.frac (1478367841335) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((268922258649 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-280833555239 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) - (1 : Rat)) = N3.frac (-280833555239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (510054175605323184259 : Int) * (-280833555239 : Int) * (176422225195808351224636375040000 : Int) = (-143240327499740134729047251782901 : Int) * 320910158181156205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) - (1 : Rat))) = N3.frac (-143240327499740134729047251782901) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (23479701477500000 : Int) * (1478367841333 : Int) * (2205277814947604390307954688 : Int) = (1084738612138591427172109375 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.lo) = N3.frac (1084738612138591427172109375) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (176422225195808351224636375040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-143240327499740134729047251782901 : Int) * 2205277814947604390307954688 + (1084738612138591427172109375 : Int) * 176422225195808351224636375040000) * (176422225195808351224636375040000 : Int) = (-56461238528652820555278501782901 : Int) * 176422225195808351224636375040000 * 2205277814947604390307954688 := rfl
  have hBridge57 : ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.lo)) = N3.frac (-56461238528652820555278501782901) (176422225195808351224636375040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1075689034639 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1123334220913 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1123334220913) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (320910158181156205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (510054175605323184259 : Int) * (-1123334220913 : Int) * (705688900783233404898545500160000 : Int) = (-572961309977028209365160110208467 : Int) * 320910158181156205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) - (1 : Rat))) = N3.frac (-572961309977028209365160110208467) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (64182031636231241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (23479701477500000 : Int) * (1478367841335 : Int) * (2205277814947604390307954688 : Int) = (1084738612140058908514453125 : Int) * 64182031636231241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.hi) = N3.frac (1084738612140058908514453125) (2205277814947604390307954688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2205277814947604390307954688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (705688900783233404898545500160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-572961309977028209365160110208467 : Int) * 2205277814947604390307954688 + (1084738612140058908514453125 : Int) * 705688900783233404898545500160000) * (705688900783233404898545500160000 : Int) = (-225844954092209358640535110208467 : Int) * 705688900783233404898545500160000 * 2205277814947604390307954688 := rfl
  have hBridge77 : ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.hi)) = N3.frac (-225844954092209358640535110208467) (705688900783233404898545500160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (176422225195808351224636375040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-351881902703 : Int) * 176422225195808351224636375040000 ≤ (-56461238528652820555278501782901 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110119423954450134043901059661824 rfl
  have hInt80 : (-56461238528652820555278501782901 : Int) * 1099511627776 < ((-351881902703 : Int)+1) * 176422225195808351224636375040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66302801241358217180735315378175 rfl
  have hBridge81 : (rdn ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.lo))) = N3.frac (-351881902703) 1099511627776 := root129_rdn_cert (-351881902703 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (705688900783233404898545500160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-351881902667 : Int)-1) * 705688900783233404898545500160000 < (-225844954092209358640535110208467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372541629800492621079392559300607 rfl
  have hInt84 : (-225844954092209358640535110208467 : Int) * 1099511627776 ≤ (-351881902667 : Int) * 705688900783233404898545500160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 333147270982740783819152940859392 rfl
  have hBridge85 : (rup ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.hi))) = N3.frac (-351881902667) 1099511627776 := root129_rup_cert (-351881902667 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G026082P04.g.lo = N3.frac (-351881902703) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-351881902703 : Int) * 1099511627776 = (-351881902703 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.lo))) = q11EdgeS003G026082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G026082P04.g.hi = N3.frac (-351881902667) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-351881902667 : Int) * 1099511627776 = (-351881902667 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G026082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G026082Y * q11EdgeS003G026082P04AtanValue.hi))) = q11EdgeS003G026082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G026082P04.l.lo = N3.frac (268922258649) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (268922258649 : Int) * 549755813888 = (268922258649 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.lo) = q11EdgeS003G026082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G026082P04.l.hi = N3.frac (1075689034639) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1075689034639 : Int) * 2199023255552 = (1075689034639 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G026082P04LogValue.hi) = q11EdgeS003G026082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G026082P04.a.lo = N3.frac (1478367841333) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478367841333 : Int) * 1099511627776 = (1478367841333 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G026082P04AtanValue.lo = q11EdgeS003G026082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G026082P04.a.hi = N3.frac (1478367841335) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1478367841335 : Int) * 1099511627776 = (1478367841335 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G026082P04AtanValue.hi = q11EdgeS003G026082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G026082P04_exact : edge (q11EdgeS003G026082X - pinnedEdge 4) q11EdgeS003G026082Y = q11EdgeS003G026082P04 := by
  rw [q11EdgeS003G026082P04U_exact]
  exact q11EdgeS003G026082P04AtU_exact

end Li2Lean.P0.Q11Data
end
