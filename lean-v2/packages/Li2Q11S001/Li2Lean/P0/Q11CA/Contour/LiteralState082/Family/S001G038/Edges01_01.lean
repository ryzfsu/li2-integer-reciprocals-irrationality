/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082P01U : Rat := ((1268432181508798445783 : Rat) / 627271170013712022500)
def q11EdgeS001G038082P01LogArgument : Rat := ((1616364100755236416551913993877196390483089 : Rat) / 393469120730371212793470669561040506250000)
def q11EdgeS001G038082P01AtanArgument : Rat := ((181204597358399777969 : Rat) / 12325435512500000000)
theorem q11EdgeS001G038082P01U_exact : q11EdgeS001G038082X - pinnedEdge 1 = q11EdgeS001G038082P01U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (12 : Int) * 1254542340027424045000) * (627271170013712022500 : Int) = (1268432181508798445783 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 1) = N3.frac (1268432181508798445783) (627271170013712022500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P01U = N3.frac (1268432181508798445783) (627271170013712022500) := rfl
  have hInt9 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1268432181508798445783 : Int) * 627271170013712022500 = (1268432181508798445783 : Int) * 627271170013712022500 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 1) = q11EdgeS001G038082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P01LogArgument_exact : q11EdgeS001G038082P01U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P01LogArgument := by
  have hBridge1 : q11EdgeS001G038082P01U = N3.frac (1268432181508798445783) (627271170013712022500) := rfl
  have hInt2 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1268432181508798445783 : Int) * (1268432181508798445783 : Int) * (393469120730371212793470669561040506250000 : Int) = (1608920199087169405806757743877196390483089 : Int) * 627271170013712022500 * 627271170013712022500 := rfl
  have hBridge6 : (q11EdgeS001G038082P01U * q11EdgeS001G038082P01U) = N3.frac (1608920199087169405806757743877196390483089) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01U ^ 2) = (q11EdgeS001G038082P01U * q11EdgeS001G038082P01U) := pow_two q11EdgeS001G038082P01U
  have hBridge8 : (q11EdgeS001G038082P01U ^ 2) = N3.frac (1608920199087169405806757743877196390483089) (393469120730371212793470669561040506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1608920199087169405806757743877196390483089 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 393469120730371212793470669561040506250000) * (393469120730371212793470669561040506250000 : Int) = (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P01U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P01LogArgument = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := rfl
  have hInt23 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 = (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P01U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P01AtanArgument_exact : q11EdgeS001G038082P01U / q11EdgeS001G038082Y = q11EdgeS001G038082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P01U = N3.frac (1268432181508798445783) (627271170013712022500) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1268432181508798445783 : Int) * 250908468005484809 * (12325435512500000000 : Int) = (181204597358399777969 : Int) * 627271170013712022500 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P01U / q11EdgeS001G038082Y) = N3.frac (181204597358399777969) (12325435512500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P01AtanArgument = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hInt10 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (181204597358399777969 : Int) * 12325435512500000000 = (181204597358399777969 : Int) * 12325435512500000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P01U / q11EdgeS001G038082Y) = q11EdgeS001G038082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P01LogK : Int := 2
def q11EdgeS001G038082P01LogDown : Rat := ((1129193518541 : Rat) / 1099511627776)
def q11EdgeS001G038082P01LogUp : Rat := ((564596759271 : Rat) / 549755813888)
def q11EdgeS001G038082P01LogY : Rat := ((29681890765 : Rat) / 2228705146317)
theorem q11EdgeS001G038082P01LogK_exact : logRed q11EdgeS001G038082P01LogArgument = q11EdgeS001G038082P01LogK := by
  have hBridge1 : q11EdgeS001G038082P01LogArgument = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := rfl
  have hInt2 : (393469120730371212793470669561040506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (159273521193739409359845186126801348929809 : Int) * 1616364100755236416551913993877196390483089 + (-654292772405016392999198302355052562052746 : Int) * 393469120730371212793470669561040506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P01LogArgument.num = (1616364100755236416551913993877196390483089 : Int) ∧ q11EdgeS001G038082P01LogArgument.den = (393469120730371212793470669561040506250000 : Nat) := N3.canonical hInt2 (159273521193739409359845186126801348929809) (-654292772405016392999198302355052562052746) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1616364100755236416551913993877196390483089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1616364100755236416551913993877196390483089 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1616364100755236416551913993877196390483089 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 393469120730371212793470669561040506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (393469120730371212793470669561040506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 393469120730371212793470669561040506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1616364100755236416551913993877196390483089 : Int) * 1 * (1573876482921484851173882678244162025000000 : Int) = (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P01LogArgument / pow2z (2 : Int)) = N3.frac (1616364100755236416551913993877196390483089) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1616364100755236416551913993877196390483089 : Int) * 3 ≤ (4 : Int) * 1573876482921484851173882678244162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1446413629420230155039788731345058928550733 rfl
  have hBridge42 : (q11EdgeS001G038082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt45 : (2 : Int) * 1573876482921484851173882678244162025000000 ≤ (1616364100755236416551913993877196390483089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1701339336422739547307976625143265121449267 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1616364100755236416551913993877196390483089 : Int) - (Nat.log2 393469120730371212793470669561040506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G038082P01LogDown_exact : rdn (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK) = q11EdgeS001G038082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogArgument = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := rfl
  have hInt10 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1616364100755236416551913993877196390483089 : Int) * 1 * (1573876482921484851173882678244162025000000 : Int) = (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK) = N3.frac (1616364100755236416551913993877196390483089) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1573876482921484851173882678244162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1129193518541 : Int) * 1573876482921484851173882678244162025000000 ≤ (1616364100755236416551913993877196390483089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1034889177441828965411591845447295865680064 rfl
  have hInt18 : (1616364100755236416551913993877196390483089 : Int) * 1099511627776 < ((1129193518541 : Int)+1) * 1573876482921484851173882678244162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 538987305479655885762290832796866159319935 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK)) = N3.frac (1129193518541) 1099511627776 := root129_rdn_cert (1129193518541 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P01LogDown = N3.frac (1129193518541) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129193518541 : Int) * 1099511627776 = (1129193518541 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK)) = q11EdgeS001G038082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P01LogUp_exact : rup (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK) = q11EdgeS001G038082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogArgument = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := rfl
  have hInt10 : (393469120730371212793470669561040506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1616364100755236416551913993877196390483089 : Int) * 1 * (1573876482921484851173882678244162025000000 : Int) = (1616364100755236416551913993877196390483089 : Int) * 393469120730371212793470669561040506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK) = N3.frac (1616364100755236416551913993877196390483089) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1573876482921484851173882678244162025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1129193518542 : Int)-1) * 1573876482921484851173882678244162025000000 < (1616364100755236416551913993877196390483089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1034889177441828965411591845447295865680063 rfl
  have hInt18 : (1616364100755236416551913993877196390483089 : Int) * 1099511627776 ≤ (1129193518542 : Int) * 1573876482921484851173882678244162025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 538987305479655885762290832796866159319936 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK)) = N3.frac (1129193518542) 1099511627776 := root129_rup_cert (1129193518542 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P01LogUp = N3.frac (564596759271) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1129193518542 : Int) * 549755813888 = (564596759271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P01LogArgument / pow2z q11EdgeS001G038082P01LogK)) = q11EdgeS001G038082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P01LogY_exact : logCoordinate q11EdgeS001G038082P01LogDown = q11EdgeS001G038082P01LogY := by
  have hBridge1 : q11EdgeS001G038082P01LogDown = N3.frac (1129193518541) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1129193518541 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (29681890765 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P01LogDown - (1 : Rat)) = N3.frac (29681890765) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1129193518541 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2228705146317 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P01LogDown + (1 : Rat)) = N3.frac (2228705146317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29681890765 : Int) * 1099511627776 * (2228705146317 : Int) = (29681890765 : Int) * 1099511627776 * (2228705146317 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P01LogDown - (1 : Rat)) / (q11EdgeS001G038082P01LogDown + (1 : Rat))) = N3.frac (29681890765) (2228705146317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P01LogDown = ((q11EdgeS001G038082P01LogDown - (1 : Rat)) / (q11EdgeS001G038082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P01LogDown = N3.frac (29681890765) (2228705146317) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt23 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29681890765 : Int) * 2228705146317 = (29681890765 : Int) * 2228705146317 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P01LogDown = q11EdgeS001G038082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P01LogH0 : Rat := ((77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116 : Rat) / 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191)
def q11EdgeS001G038082P01LogH1 : Rat := ((5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693 : Rat) / 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119)
def q11EdgeS001G038082P01LogH2 : Rat := ((3145865797430128809133447756958173175207550211091722048246150283414003307296 : Rat) / 15727336181505662509670474193638475162179314605736577608842227817748468478355)
def q11EdgeS001G038082P01LogH3 : Rat := ((90477753984734879644129637514243504618647768177677 : Rat) / 633256905068101442568602236897304560782170893865439)
def q11EdgeS001G038082P01LogH4 : Rat := ((2023937853821227877625052 : Rat) / 18212797640472894721769793)
def q11EdgeS001G038082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P01LogP1 : Rat := ((881014639385392285225 : Rat) / 4967126629219880378664489)
def q11EdgeS001G038082P01LogP2 : Rat := ((776186794811372811230304031060947753300625 : Rat) / 24672346950705251009166320918076801069435229631121)
def q11EdgeS001G038082P01LogP3 : Rat := ((683831929126445092994304592324885086174119228748232405170765625 : Rat) / 122550671544199967607821876833546559705293360564181124224744632346091962169)
def q11EdgeS001G038082P01LogP4 : Rat := ((602465940439552158833559601832713489657975002454747256148519613271143845581625390625 : Rat) / 608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641)
def q11EdgeS001G038082P01LogP5 : Rat := ((530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625 : Rat) / 3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449)
def q11EdgeS001G038082P01LogP6 : Rat := ((467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625 : Rat) / 15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561)
theorem q11EdgeS001G038082P01LogH6_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 6 0 = q11EdgeS001G038082P01LogH6 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P01LogH5_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 5 1 = q11EdgeS001G038082P01LogH5 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4967126629219880378664489 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH6)) = q11EdgeS001G038082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 5 0 q11EdgeS001G038082P01LogH6 q11EdgeS001G038082P01LogH5 q11EdgeS001G038082P01LogH6_exact hBridge32
theorem q11EdgeS001G038082P01LogH4_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 4 2 = q11EdgeS001G038082P01LogH4 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH4 = N3.frac (2023937853821227877625052) (18212797640472894721769793) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54638392921418684165309379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (1 : Int) * (54638392921418684165309379 : Int) = (881014639385392285225 : Int) * 4967126629219880378664489 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH5) = N3.frac (881014639385392285225) (54638392921418684165309379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54638392921418684165309379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18212797640472894721769793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54638392921418684165309379 + (881014639385392285225 : Int) * 9) * (18212797640472894721769793 : Int) = (2023937853821227877625052 : Int) * 9 * 54638392921418684165309379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH5)) = N3.frac (2023937853821227877625052) (18212797640472894721769793) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18212797640472894721769793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18212797640472894721769793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2023937853821227877625052 : Int) * 18212797640472894721769793 = (2023937853821227877625052 : Int) * 18212797640472894721769793 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH5)) = q11EdgeS001G038082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 4 1 q11EdgeS001G038082P01LogH5 q11EdgeS001G038082P01LogH4 q11EdgeS001G038082P01LogH5_exact hBridge32
theorem q11EdgeS001G038082P01LogH3_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 3 3 = q11EdgeS001G038082P01LogH3 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH3 = N3.frac (90477753984734879644129637514243504618647768177677) (633256905068101442568602236897304560782170893865439) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH4 = N3.frac (2023937853821227877625052) (18212797640472894721769793) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18212797640472894721769793 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (90465272152585920366943176699614937254595841980777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (2023937853821227877625052 : Int) * (90465272152585920366943176699614937254595841980777 : Int) = (1783118878422753883780116375509623435989456700 : Int) * 4967126629219880378664489 * 18212797640472894721769793 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH4) = N3.frac (1783118878422753883780116375509623435989456700) (90465272152585920366943176699614937254595841980777) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90465272152585920366943176699614937254595841980777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (633256905068101442568602236897304560782170893865439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 90465272152585920366943176699614937254595841980777 + (1783118878422753883780116375509623435989456700 : Int) * 7) * (633256905068101442568602236897304560782170893865439 : Int) = (90477753984734879644129637514243504618647768177677 : Int) * 7 * 90465272152585920366943176699614937254595841980777 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH4)) = N3.frac (90477753984734879644129637514243504618647768177677) (633256905068101442568602236897304560782170893865439) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (633256905068101442568602236897304560782170893865439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (633256905068101442568602236897304560782170893865439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90477753984734879644129637514243504618647768177677 : Int) * 633256905068101442568602236897304560782170893865439 = (90477753984734879644129637514243504618647768177677 : Int) * 633256905068101442568602236897304560782170893865439 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH4)) = q11EdgeS001G038082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 3 2 q11EdgeS001G038082P01LogH4 q11EdgeS001G038082P01LogH3 q11EdgeS001G038082P01LogH4_exact hBridge32
theorem q11EdgeS001G038082P01LogH2_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 2 4 = q11EdgeS001G038082P01LogH2 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH2 = N3.frac (3145865797430128809133447756958173175207550211091722048246150283414003307296) (15727336181505662509670474193638475162179314605736577608842227817748468478355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH3 = N3.frac (90477753984734879644129637514243504618647768177677) (633256905068101442568602236897304560782170893865439) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (633256905068101442568602236897304560782170893865439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3145467236301132501934094838727695032435862921147315521768445563549693695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (90477753984734879644129637514243504618647768177677 : Int) * (3145467236301132501934094838727695032435862921147315521768445563549693695671 : Int) = (79712225799261439870583646095628554337457988881305295540943972861922325 : Int) * 4967126629219880378664489 * 633256905068101442568602236897304560782170893865439 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH3) = N3.frac (79712225799261439870583646095628554337457988881305295540943972861922325) (3145467236301132501934094838727695032435862921147315521768445563549693695671) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3145467236301132501934094838727695032435862921147315521768445563549693695671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15727336181505662509670474193638475162179314605736577608842227817748468478355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3145467236301132501934094838727695032435862921147315521768445563549693695671 + (79712225799261439870583646095628554337457988881305295540943972861922325 : Int) * 5) * (15727336181505662509670474193638475162179314605736577608842227817748468478355 : Int) = (3145865797430128809133447756958173175207550211091722048246150283414003307296 : Int) * 5 * 3145467236301132501934094838727695032435862921147315521768445563549693695671 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH3)) = N3.frac (3145865797430128809133447756958173175207550211091722048246150283414003307296) (15727336181505662509670474193638475162179314605736577608842227817748468478355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15727336181505662509670474193638475162179314605736577608842227817748468478355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15727336181505662509670474193638475162179314605736577608842227817748468478355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3145865797430128809133447756958173175207550211091722048246150283414003307296 : Int) * 15727336181505662509670474193638475162179314605736577608842227817748468478355 = (3145865797430128809133447756958173175207550211091722048246150283414003307296 : Int) * 15727336181505662509670474193638475162179314605736577608842227817748468478355 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH3)) = q11EdgeS001G038082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 2 3 q11EdgeS001G038082P01LogH3 q11EdgeS001G038082P01LogH2 q11EdgeS001G038082P01LogH3_exact hBridge32
theorem q11EdgeS001G038082P01LogH1_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 1 5 = q11EdgeS001G038082P01LogH1 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH1 = N3.frac (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693) (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH2 = N3.frac (3145865797430128809133447756958173175207550211091722048246150283414003307296) (15727336181505662509670474193638475162179314605736577608842227817748468478355) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15727336181505662509670474193638475162179314605736577608842227817748468478355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (3145865797430128809133447756958173175207550211091722048246150283414003307296 : Int) * (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) = (554310764215548893836993730487982392218444870806775877150098515467167474471179131101702671100320 : Int) * 4967126629219880378664489 * 15727336181505662509670474193638475162179314605736577608842227817748468478355 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH2) = N3.frac (554310764215548893836993730487982392218444870806775877150098515467167474471179131101702671100320) (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 + (554310764215548893836993730487982392218444870806775877150098515467167474471179131101702671100320 : Int) * 3) * (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) = (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693 : Int) * 3 * 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH2)) = N3.frac (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693) (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693 : Int) * 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 = (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693 : Int) * 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH2)) = q11EdgeS001G038082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 1 4 q11EdgeS001G038082P01LogH2 q11EdgeS001G038082P01LogH1 q11EdgeS001G038082P01LogH2_exact hBridge32
theorem q11EdgeS001G038082P01LogH0_exact : hsum (q11EdgeS001G038082P01LogY ^ 2) 0 6 = q11EdgeS001G038082P01LogH0 := by
  have hBridge1 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt2 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge6 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge8 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P01LogH0 = N3.frac (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116) (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P01LogH1 = N3.frac (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693) (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119) := rfl
  have hInt19 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (881014639385392285225 : Int) * (5208532334354221295630128057461038720628276050976341877312951824470989468571460652039411321931342693 : Int) * (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) = (4588793236278239751900766667816063643443642302188409091619363530169205238749494960068870116469491951581541148007875610925 : Int) * 4967126629219880378664489 * 15623934070770017240208873191191652214708172818316605304307405177866566903290968418724928857780727119 := rfl
  have hBridge23 : ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH1) = N3.frac (4588793236278239751900766667816063643443642302188409091619363530169205238749494960068870116469491951581541148007875610925) (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 + (4588793236278239751900766667816063643443642302188409091619363530169205238749494960068870116469491951581541148007875610925 : Int) * 1) * (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) = (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116 : Int) * 1 * 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH1)) = N3.frac (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116) (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116 : Int) * 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 = (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116 : Int) * 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P01LogY ^ 2) * q11EdgeS001G038082P01LogH1)) = q11EdgeS001G038082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 0 5 q11EdgeS001G038082P01LogH1 q11EdgeS001G038082P01LogH0 q11EdgeS001G038082P01LogH1_exact hBridge32
theorem q11EdgeS001G038082P01LogP0_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P01LogP0 := by
  have hBridge1 : q11EdgeS001G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P01LogP1_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P01LogP1 := by
  have hBridge1 : q11EdgeS001G038082P01LogP1 = N3.frac (881014639385392285225) (4967126629219880378664489) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (881014639385392285225 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 1 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP0 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (881014639385392285225 : Int) * 4967126629219880378664489 = (881014639385392285225 : Int) * 4967126629219880378664489 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP0 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 0 q11EdgeS001G038082P01LogP0 q11EdgeS001G038082P01LogP1 q11EdgeS001G038082P01LogP0_exact hBridge19
theorem q11EdgeS001G038082P01LogP2_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P01LogP2 := by
  have hBridge1 : q11EdgeS001G038082P01LogP2 = N3.frac (776186794811372811230304031060947753300625) (24672346950705251009166320918076801069435229631121) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP1 = N3.frac (881014639385392285225) (4967126629219880378664489) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24672346950705251009166320918076801069435229631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881014639385392285225 : Int) * (881014639385392285225 : Int) * (24672346950705251009166320918076801069435229631121 : Int) = (776186794811372811230304031060947753300625 : Int) * 4967126629219880378664489 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP1 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (776186794811372811230304031060947753300625) (24672346950705251009166320918076801069435229631121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24672346950705251009166320918076801069435229631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24672346950705251009166320918076801069435229631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (776186794811372811230304031060947753300625 : Int) * 24672346950705251009166320918076801069435229631121 = (776186794811372811230304031060947753300625 : Int) * 24672346950705251009166320918076801069435229631121 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP1 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 1 q11EdgeS001G038082P01LogP1 q11EdgeS001G038082P01LogP2 q11EdgeS001G038082P01LogP1_exact hBridge19
theorem q11EdgeS001G038082P01LogP3_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P01LogP3 := by
  have hBridge1 : q11EdgeS001G038082P01LogP3 = N3.frac (683831929126445092994304592324885086174119228748232405170765625) (122550671544199967607821876833546559705293360564181124224744632346091962169) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP2 = N3.frac (776186794811372811230304031060947753300625) (24672346950705251009166320918076801069435229631121) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (24672346950705251009166320918076801069435229631121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122550671544199967607821876833546559705293360564181124224744632346091962169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (776186794811372811230304031060947753300625 : Int) * (881014639385392285225 : Int) * (122550671544199967607821876833546559705293360564181124224744632346091962169 : Int) = (683831929126445092994304592324885086174119228748232405170765625 : Int) * 24672346950705251009166320918076801069435229631121 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP2 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (683831929126445092994304592324885086174119228748232405170765625) (122550671544199967607821876833546559705293360564181124224744632346091962169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122550671544199967607821876833546559705293360564181124224744632346091962169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122550671544199967607821876833546559705293360564181124224744632346091962169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (683831929126445092994304592324885086174119228748232405170765625 : Int) * 122550671544199967607821876833546559705293360564181124224744632346091962169 = (683831929126445092994304592324885086174119228748232405170765625 : Int) * 122550671544199967607821876833546559705293360564181124224744632346091962169 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP2 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 2 q11EdgeS001G038082P01LogP2 q11EdgeS001G038082P01LogP3 q11EdgeS001G038082P01LogP2_exact hBridge19
theorem q11EdgeS001G038082P01LogP4_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P01LogP4 := by
  have hBridge1 : q11EdgeS001G038082P01LogP4 = N3.frac (602465940439552158833559601832713489657975002454747256148519613271143845581625390625) (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP3 = N3.frac (683831929126445092994304592324885086174119228748232405170765625) (122550671544199967607821876833546559705293360564181124224744632346091962169) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (122550671544199967607821876833546559705293360564181124224744632346091962169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (683831929126445092994304592324885086174119228748232405170765625 : Int) * (881014639385392285225 : Int) * (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 : Int) = (602465940439552158833559601832713489657975002454747256148519613271143845581625390625 : Int) * 122550671544199967607821876833546559705293360564181124224744632346091962169 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP3 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (602465940439552158833559601832713489657975002454747256148519613271143845581625390625) (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (602465940439552158833559601832713489657975002454747256148519613271143845581625390625 : Int) * 608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 = (602465940439552158833559601832713489657975002454747256148519613271143845581625390625 : Int) * 608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP3 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 3 q11EdgeS001G038082P01LogP3 q11EdgeS001G038082P01LogP4 q11EdgeS001G038082P01LogP3_exact hBridge19
theorem q11EdgeS001G038082P01LogP5_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P01LogP5 := by
  have hBridge1 : q11EdgeS001G038082P01LogP5 = N3.frac (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625) (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP4 = N3.frac (602465940439552158833559601832713489657975002454747256148519613271143845581625390625) (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (602465940439552158833559601832713489657975002454747256148519613271143845581625390625 : Int) * (881014639385392285225 : Int) * (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 : Int) = (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625 : Int) * 608724704055974697670475578877596839534084655259088518349639162774022087141206561768503721731716641 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP4 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625) (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625 : Int) * 3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 = (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625 : Int) * 3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP4 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 4 q11EdgeS001G038082P01LogP4 q11EdgeS001G038082P01LogP5 q11EdgeS001G038082P01LogP4_exact hBridge19
theorem q11EdgeS001G038082P01LogP6_exact : (q11EdgeS001G038082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P01LogP6 := by
  have hBridge1 : q11EdgeS001G038082P01LogP6 = N3.frac (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625) (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561) := rfl
  have hBridge2 : q11EdgeS001G038082P01LogP5 = N3.frac (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625) (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449) := rfl
  have hBridge3 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hInt4 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge8 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge10 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge9.trans hBridge8
  have hInt11 : (3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (530781313258333272092646921162079518853001630200664657553888567167372809991466802753115487937852041015625 : Int) * (881014639385392285225 : Int) * (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 : Int) = (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625 : Int) * 3023612687380422845779500234492771653779723300018858797950180267794745684217234478883372770539327875245301128161756957061449 * 4967126629219880378664489 := rfl
  have hBridge15 : (q11EdgeS001G038082P01LogP5 * (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625) (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625 : Int) * 15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 = (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625 : Int) * 15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 := rfl
  have hBridge19 : (q11EdgeS001G038082P01LogP5 * (q11EdgeS001G038082P01LogY ^ 2)) = q11EdgeS001G038082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01LogY ^ 2) 5 q11EdgeS001G038082P01LogP5 q11EdgeS001G038082P01LogP6 q11EdgeS001G038082P01LogP5_exact hBridge19
def q11EdgeS001G038082P01LogPositive : QI := ⟨((1553535088669 : Rat) / 1099511627776), ((1553535088671 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P01LogPositive_exact : logPos q11EdgeS001G038082P01LogArgument q11EdgeS001G038082P01LogK = q11EdgeS001G038082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P01LogArgument q11EdgeS001G038082P01LogK q11EdgeS001G038082P01LogDown q11EdgeS001G038082P01LogUp q11EdgeS001G038082P01LogY q11EdgeS001G038082P01LogH0 q11EdgeS001G038082P01LogP6 q11EdgeS001G038082P01LogPositive
    q11EdgeS001G038082P01LogDown_exact q11EdgeS001G038082P01LogUp_exact q11EdgeS001G038082P01LogY_exact q11EdgeS001G038082P01LogH0_exact q11EdgeS001G038082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01LogDown = N3.frac (1129193518541) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P01LogUp = N3.frac (564596759271) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P01LogY = N3.frac (29681890765) (2228705146317) := rfl
  have hBridge7 : q11EdgeS001G038082P01LogH0 = N3.frac (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116) (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191) := rfl
  have hBridge8 : q11EdgeS001G038082P01LogP6 = N3.frac (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625) (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1129193518541 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129193518540 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2228705146317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2228705146316 rfl
  have hInt15 : (0 : Int) * 2228705146317 ≤ (29681890765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29681890765 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G038082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29681890765 : Int) * (77610647769333797948092406785315621843989675009452897556479579570261975100147767786299969980625884956580977163966436440188116 : Int) * (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) = (2303630769290256707517859958327683093621349405418431247684162298757641587355735978791541572487716683612693332057811260543979115163148740 : Int) * 2228705146317 * 77606058976097519708340506018647805780346231367150709147387960206731805894909018291339901110509415464629395622818428564577191 := rfl
  have hBridge21 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0) = N3.frac (2303630769290256707517859958327683093621349405418431247684162298757641587355735978791541572487716683612693332057811260543979115163148740) (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2303630769290256707517859958327683093621349405418431247684162298757641587355735978791541572487716683612693332057811260543979115163148740 : Int) * (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) = (4607261538580513415035719916655366187242698810836862495368324597515283174711471957583083144975433367225386664115622521087958230326297480 : Int) * 1 * 172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) = N3.frac (4607261538580513415035719916655366187242698810836862495368324597515283174711471957583083144975433367225386664115622521087958230326297480) (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33472180647530754040182064877406050780402165352698829205934721547803968952172718385633979849107094898503607411343184288693396873630184570919743067586355568411837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29681890765 : Int) * (467626107292795424725747752308507862657285163681576839948582286737775382258682430610161351593623069735503773599317148681640625 : Int) * (33472180647530754040182064877406050780402165352698829205934721547803968952172718385633979849107094898503607411343184288693396873630184570919743067586355568411837 : Int) = (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 2228705146317 * 15018667095934383673187276453215352402086165704594067768881259659041775120600217644224755990170737125232753306813785896123841383439299893988527184561 := rfl
  have hBridge31 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) = N3.frac (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125) (33472180647530754040182064877406050780402165352698829205934721547803968952172718385633979849107094898503607411343184288693396873630184570919743067586355568411837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2228705146317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (29681890765 : Int) * (29681890765 : Int) * (4967126629219880378664489 : Int) = (881014639385392285225 : Int) * 2228705146317 * 2228705146317 := rfl
  have hBridge36 : (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) = N3.frac (881014639385392285225) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G038082P01LogY ^ 2) = (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogY) := pow_two q11EdgeS001G038082P01LogY
  have hBridge38 : (q11EdgeS001G038082P01LogY ^ 2) = N3.frac (881014639385392285225) (4967126629219880378664489) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4967126629219880378664489 - (881014639385392285225 : Int) * 1) * (4967126629219880378664489 : Int) = (4966245614580494986379264 : Int) * 1 * 4967126629219880378664489 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2)) = N3.frac (4966245614580494986379264) (4967126629219880378664489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33472180647530754040182064877406050780402165352698829205934721547803968952172718385633979849107094898503607411343184288693396873630184570919743067586355568411837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4967126629219880378664489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33466243717920554324177899049181699504744294695454483342442585854703273520977914187622824971594397932675452141405709310988001962591936853661697300309670900006912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4966245614580494986379264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 4967126629219880378664489 * (33466243717920554324177899049181699504744294695454483342442585854703273520977914187622824971594397932675452141405709310988001962591936853661697300309670900006912 : Int) = (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 33472180647530754040182064877406050780402165352698829205934721547803968952172718385633979849107094898503607411343184288693396873630184570919743067586355568411837 * (4966245614580494986379264 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))) = N3.frac (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125) (33466243717920554324177899049181699504744294695454483342442585854703273520977914187622824971594397932675452141405709310988001962591936853661697300309670900006912) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33466243717920554324177899049181699504744294695454483342442585854703273520977914187622824971594397932675452141405709310988001962591936853661697300309670900006912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * (16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 : Int) = (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 1 * 33466243717920554324177899049181699504744294695454483342442585854703273520977914187622824971594397932675452141405709310988001962591936853661697300309670900006912 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2)))) = N3.frac (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125) (16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G038082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G038082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G038082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G038082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((564596759271 : Int) * 1099511627776 - (1129193518541 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1129193518541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1129193518541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1129193518541 : Int) = (1 : Int) * 1099511627776 * (1129193518541 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) / q11EdgeS001G038082P01LogDown) = N3.frac (1) (1129193518541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4607261538580513415035719916655366187242698810836862495368324597515283174711471957583083144975433367225386664115622521087958230326297480 : Int) * 16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 - (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547) * (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) = (3120108056072844376005353893127705421441164539525970605366930523228242333568815690538237484740595783820098333152745083965585021475834339319282173956850913992405 : Int) * 172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 * 16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) = N3.frac (3120108056072844376005353893127705421441164539525970605366930523228242333568815690538237484740595783820098333152745083965585021475834339319282173956850913992405) (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G038082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((3120108056072844376005353893127705421441164539525970605366930523228242333568815690538237484740595783820098333152745083965585021475834339319282173956850913992405 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) * (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Int) = (78916232774321146768799147851521585801800133596942103626511643702155919796560422609116950089970785828838467877428776686364024640661259862767241794514729166655741656927966332889 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogK : Rat) * L2.lo)) = N3.frac (78916232774321146768799147851521585801800133596942103626511643702155919796560422609116950089970785828838467877428776686364024640661259862767241794514729166655741656927966332889) (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4607261538580513415035719916655366187242698810836862495368324597515283174711471957583083144975433367225386664115622521087958230326297480 : Int) * 16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 + (13880027035526923668201424866965406959537160859851709006307707651564557095308330878195501537026678626473200450220222485759720792236328125 : Int) * 172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547) * (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) = (3120108056072844376005548213506202798372519359474108121064364043480280257494903998445359388539930100452393070174263457466355646282137422434082810047942222586155 : Int) * 172961023025409153867237818631548277112177545942045156177719594170908383025390846736403523638478197579502999709732825177940020750895855547 * 16733121858960277162088949524590849752372147347727241671221292927351636760488957093811412485797198966337726070702854655494000981295968426830848650154835450003456 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) = N3.frac (3120108056072844376005548213506202798372519359474108121064364043480280257494903998445359388539930100452393070174263457466355646282137422434082810047942222586155) (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1129193518541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3120108056072844376005548213506202798372519359474108121064364043480280257494903998445359388539930100452393070174263457466355646282137422434082810047942222586155 : Int) * 1129193518541 + (1 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) * (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) = (3120108056176574915624713578039099616205509054176692843659266821495258773857019778826165703503795905255152301356877577312131933984749823740798839107615383789867 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 * 1129193518541 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) / q11EdgeS001G038082P01LogDown)) = N3.frac (3120108056176574915624713578039099616205509054176692843659266821495258773857019778826165703503795905255152301356877577312131933984749823740798839107615383789867) (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G038082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3120108056176574915624713578039099616205509054176692843659266821495258773857019778826165703503795905255152301356877577312131933984749823740798839107615383789867 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192) * (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Int) = (78916232774370609344641825631165997878289386549515400237737509238433308285179894249356117843862752420076687016053584653967362442355536410007705375070124306241758255201323579431 : Int) * 117131853012721940134622646672135948266605031434090691698549050491461457323422699656679887400580392764364082494919982588458006869071778987815940551083848150024192 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) / q11EdgeS001G038082P01LogDown)) + ((q11EdgeS001G038082P01LogK : Rat) * L2.hi)) = N3.frac (78916232774370609344641825631165997878289386549515400237737509238433308285179894249356117843862752420076687016053584653967362442355536410007705375070124306241758255201323579431) (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1553535088669 : Int) * 55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 ≤ (78916232774321146768799147851521585801800133596942103626511643702155919796560422609116950089970785828838467877428776686364024640661259862767241794514729166655741656927966332889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31356145912342631403427443654923530820425858550554539184369028689250478330777650586992939628059202006318805412022065201119844541654646295754238066385972001399610252109874724864 rfl
  have hInt114 : (78916232774321146768799147851521585801800133596942103626511643702155919796560422609116950089970785828838467877428776686364024640661259862767241794514729166655741656927966332889 : Int) * 1099511627776 < ((1553535088669 : Int)+1) * 55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24496674013309844017821300676501157645934725438632077569470965021964282126939624868806109463556662158207219642394582990550576519418551540080236759989916894600389747890125275135 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogK : Rat) * L2.lo))) = N3.frac (1553535088669) 1099511627776 := root129_rdn_cert (1553535088669 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1553535088671 : Int)-1) * 55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 < (78916232774370609344641825631165997878289386549515400237737509238433308285179894249356117843862752420076687016053584653967362442355536410007705375070124306241758255201323579431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29888003265466656369671660006709575608144759520783973017379631562355432081496374164479836518587682334551982952565636841116920639644520809227575305109927840692907409869641875455 rfl
  have hInt118 : (78916232774370609344641825631165997878289386549515400237737509238433308285179894249356117843862752420076687016053584653967362442355536410007705375070124306241758255201323579431 : Int) * 1099511627776 ≤ (1553535088671 : Int) * 55852819925652475421248744331424688466360583989186616753839993711214760457717275455799049091615864164526025054416648191670421061073197835834474826375888896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25964816660185819051577084324715112858215824468402643736460362148859328376220901291319212573028181829974042101851011350553500421428677026606899521265961055307092590130358124544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) / q11EdgeS001G038082P01LogDown)) + ((q11EdgeS001G038082P01LogK : Rat) * L2.hi))) = N3.frac (1553535088671) 1099511627776 := root129_rup_cert (1553535088671 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G038082P01LogPositive.lo = N3.frac (1553535088669) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G038082P01LogPositive.hi = N3.frac (1553535088671) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1553535088669 : Int) * 1099511627776 = (1553535088669 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogK : Rat) * L2.lo))) = q11EdgeS001G038082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1553535088671 : Int) * 1099511627776 = (1553535088671 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P01LogY * q11EdgeS001G038082P01LogP6) / ((1 : Rat) - (q11EdgeS001G038082P01LogY ^ 2))))) + ((q11EdgeS001G038082P01LogUp - q11EdgeS001G038082P01LogDown) / q11EdgeS001G038082P01LogDown)) + ((q11EdgeS001G038082P01LogK : Rat) * L2.hi))) = q11EdgeS001G038082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G038082P01LogValue : QI := ⟨((1553535088669 : Rat) / 1099511627776), ((1553535088671 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P01LogValue_exact : logI q11EdgeS001G038082P01LogArgument = q11EdgeS001G038082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P01LogArgument q11EdgeS001G038082P01LogK q11EdgeS001G038082P01LogPositive q11EdgeS001G038082P01LogValue q11EdgeS001G038082P01LogK_exact q11EdgeS001G038082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01LogArgument = N3.frac (1616364100755236416551913993877196390483089) (393469120730371212793470669561040506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (393469120730371212793470669561040506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393469120730371212793470669561040506249999 rfl
  have hInt7 : (0 : Int) * 393469120730371212793470669561040506250000 < (1616364100755236416551913993877196390483089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1616364100755236416551913993877196390483088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P01LogPositive.lo = N3.frac (1553535088669) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082P01LogPositive.hi = N3.frac (1553535088671) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P01LogValue.lo = N3.frac (1553535088669) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082P01LogValue.hi = N3.frac (1553535088671) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1553535088669 : Int) * 1099511627776 = (1553535088669 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082P01LogPositive.lo = q11EdgeS001G038082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1553535088671 : Int) * 1099511627776 = (1553535088671 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P01LogPositive.hi = q11EdgeS001G038082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P01AtanMagnitude : Rat := ((181204597358399777969 : Rat) / 12325435512500000000)
def q11EdgeS001G038082P01AtanReduced : Rat := ((12325435512500000000 : Rat) / 181204597358399777969)
def q11EdgeS001G038082P01AtanRatio : Rat := ((12325435512500000000 : Rat) / 181204597358399777969)
def q11EdgeS001G038082P01AtanDown : Rat := ((74788166861 : Rat) / 1099511627776)
def q11EdgeS001G038082P01AtanUp : Rat := ((37394083431 : Rat) / 549755813888)
def q11EdgeS001G038082P01AtanIndex : Nat := 0
theorem q11EdgeS001G038082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P01AtanArgument = q11EdgeS001G038082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P01AtanArgument = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12325435512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12325435512499999999 rfl
  have hInt5 : (0 : Int) * 12325435512500000000 ≤ (181204597358399777969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181204597358399777969 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P01AtanMagnitude = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hInt8 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181204597358399777969 : Int) * 12325435512500000000 = (181204597358399777969 : Int) * 12325435512500000000 := rfl
  have hBridge11 : q11EdgeS001G038082P01AtanArgument = q11EdgeS001G038082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P01AtanMagnitude = q11EdgeS001G038082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P01AtanMagnitude = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12325435512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12325435512499999999 rfl
  have hInt5 : (1 : Int) * 12325435512500000000 < (181204597358399777969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168879161845899777968 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12325435512500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12325435512500000000 * (181204597358399777969 : Int) = (12325435512500000000 : Int) * 1 * (181204597358399777969 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P01AtanMagnitude) = N3.frac (12325435512500000000) (181204597358399777969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P01AtanReduced = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hInt14 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12325435512500000000 : Int) * 181204597358399777969 = (12325435512500000000 : Int) * 181204597358399777969 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P01AtanMagnitude) = q11EdgeS001G038082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P01AtanIndex_exact : atIdx q11EdgeS001G038082P01AtanReduced = q11EdgeS001G038082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P01AtanReduced = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (181204597358399777969 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181204597358399777968 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12325435512500000000 : Int) * 8 < (1 : Int) * 181204597358399777969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82601113258399777968 rfl
  have hBridge13 : q11EdgeS001G038082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P01AtanIndex]
theorem q11EdgeS001G038082P01AtanRatio_exact : (q11EdgeS001G038082P01AtanReduced - (q11EdgeS001G038082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P01AtanReduced * ((q11EdgeS001G038082P01AtanIndex : Rat) / 4)) = q11EdgeS001G038082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P01AtanReduced = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12325435512500000000 : Int) * 1 - (0 : Int) * 181204597358399777969) * (181204597358399777969 : Int) = (12325435512500000000 : Int) * 181204597358399777969 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P01AtanReduced - ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (12325435512500000000) (181204597358399777969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12325435512500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 181204597358399777969 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P01AtanReduced * ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P01AtanReduced * ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12325435512500000000 : Int) * 1 * (181204597358399777969 : Int) = (12325435512500000000 : Int) * 181204597358399777969 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P01AtanReduced - ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P01AtanReduced * ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12325435512500000000) (181204597358399777969) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P01AtanRatio = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hInt35 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (181204597358399777969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12325435512500000000 : Int) * 181204597358399777969 = (12325435512500000000 : Int) * 181204597358399777969 := rfl
  have hBridge38 : ((q11EdgeS001G038082P01AtanReduced - ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P01AtanReduced * ((q11EdgeS001G038082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P01AtanDown_exact : rdn q11EdgeS001G038082P01AtanRatio = q11EdgeS001G038082P01AtanDown := by
  have hBridge1 : q11EdgeS001G038082P01AtanRatio = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hInt2 : 0 < (181204597358399777969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (74788166861 : Int) * 181204597358399777969 ≤ (12325435512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 176669380509076314691 rfl
  have hInt4 : (12325435512500000000 : Int) * 1099511627776 < ((74788166861 : Int)+1) * 181204597358399777969 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4535216849323463277 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P01AtanRatio) = N3.frac (74788166861) 1099511627776 := root129_rdn_cert (74788166861 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74788166861 : Int) * 1099511627776 = (74788166861 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P01AtanRatio) = q11EdgeS001G038082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P01AtanUp_exact : rup q11EdgeS001G038082P01AtanRatio = q11EdgeS001G038082P01AtanUp := by
  have hBridge1 : q11EdgeS001G038082P01AtanRatio = N3.frac (12325435512500000000) (181204597358399777969) := rfl
  have hInt2 : 0 < (181204597358399777969 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((74788166862 : Int)-1) * 181204597358399777969 < (12325435512500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 176669380509076314690 rfl
  have hInt4 : (12325435512500000000 : Int) * 1099511627776 ≤ (74788166862 : Int) * 181204597358399777969 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4535216849323463278 rfl
  have hBridge5 : (rup q11EdgeS001G038082P01AtanRatio) = N3.frac (74788166862) 1099511627776 := root129_rup_cert (74788166862 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P01AtanUp = N3.frac (37394083431) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (74788166862 : Int) * 549755813888 = (37394083431 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P01AtanRatio) = q11EdgeS001G038082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P01AtanH0 : Rat := ((8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082P01AtanH1 : Rat := ((2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082P01AtanH2 : Rat := ((1220393108101585539555004481022820351472346344144085975870962705927629225693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082P01AtanH3 : Rat := ((144169970702969872882595643923352092805068816836015 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082P01AtanH4 : Rat := ((13247844586639061914428047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P01AtanP1 : Rat := ((5593269902428778593321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082P01AtanP2 : Rat := ((31284668201415638405472346131174335505809041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082P01AtanP3 : Rat := ((174983593058448760109360962245173170702182203308781687624024015161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082P01AtanP4 : Rat := ((978730464472666795614762858073733811982140265542784520635999259950926436168255957339681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082P01AtanP5 : Rat := ((5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082P01AtanP6 : Rat := ((30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082P01AtanH6_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 6 0 = q11EdgeS001G038082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P01AtanH5_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 5 1 = q11EdgeS001G038082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5593269902428778593321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH6)) = q11EdgeS001G038082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 5 0 q11EdgeS001G038082P01AtanH6 q11EdgeS001G038082P01AtanH5 q11EdgeS001G038082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_efe79ac975e1a0e2 : q11EdgeS001G038082P01AtanH4 = N3.frac (13247844586639061914428047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanH4_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 4 2 = q11EdgeS001G038082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH4 = N3.frac (13247844586639061914428047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efe79ac975e1a0e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5593269902428778593321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5593269902428778593321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH5) = N3.frac (-5593269902428778593321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5593269902428778593321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13247844586639061914428047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH5)) = N3.frac (13247844586639061914428047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13247844586639061914428047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13247844586639061914428047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH5)) = q11EdgeS001G038082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 4 1 q11EdgeS001G038082P01AtanH5 q11EdgeS001G038082P01AtanH4 q11EdgeS001G038082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9905c81b2bdc0772 : q11EdgeS001G038082P01AtanH3 = N3.frac (144169970702969872882595643923352092805068816836015) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanH3_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 3 3 = q11EdgeS001G038082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH3 = N3.frac (144169970702969872882595643923352092805068816836015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9905c81b2bdc0772
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH4 = N3.frac (13247844586639061914428047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_efe79ac975e1a0e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5593269902428778593321 : Int) * (13247844586639061914428047 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-74098770398502288509879216508560877266929274087 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH4) = N3.frac (-74098770398502288509879216508560877266929274087) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-74098770398502288509879216508560877266929274087 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144169970702969872882595643923352092805068816836015 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH4)) = N3.frac (144169970702969872882595643923352092805068816836015) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144169970702969872882595643923352092805068816836015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144169970702969872882595643923352092805068816836015 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH4)) = q11EdgeS001G038082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 3 2 q11EdgeS001G038082P01AtanH4 q11EdgeS001G038082P01AtanH3 q11EdgeS001G038082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc1e2c004387c6ad : q11EdgeS001G038082P01AtanH2 = N3.frac (1220393108101585539555004481022820351472346344144085975870962705927629225693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanH2_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 2 4 = q11EdgeS001G038082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH2 = N3.frac (1220393108101585539555004481022820351472346344144085975870962705927629225693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc1e2c004387c6ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH3 = N3.frac (144169970702969872882595643923352092805068816836015) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9905c81b2bdc0772
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5593269902428778593321 : Int) * (144169970702969872882595643923352092805068816836015 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-806381557966960169244137398404435999219999278143592421462078313631255815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH3) = N3.frac (-806381557966960169244137398404435999219999278143592421462078313631255815) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-806381557966960169244137398404435999219999278143592421462078313631255815 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220393108101585539555004481022820351472346344144085975870962705927629225693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH3)) = N3.frac (1220393108101585539555004481022820351472346344144085975870962705927629225693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220393108101585539555004481022820351472346344144085975870962705927629225693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220393108101585539555004481022820351472346344144085975870962705927629225693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH3)) = q11EdgeS001G038082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 2 3 q11EdgeS001G038082P01AtanH3 q11EdgeS001G038082P01AtanH2 q11EdgeS001G038082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_de98dad5507fde35 : q11EdgeS001G038082P01AtanH1 = N3.frac (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanH1_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 1 5 = q11EdgeS001G038082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH1 = N3.frac (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de98dad5507fde35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH2 = N3.frac (1220393108101585539555004481022820351472346344144085975870962705927629225693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc1e2c004387c6ad
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5593269902428778593321 : Int) * (1220393108101585539555004481022820351472346344144085975870962705927629225693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6825988040676109197061877973600220872722152741625253516812772089304720475141922639907092971396453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH2) = N3.frac (-6825988040676109197061877973600220872722152741625253516812772089304720475141922639907092971396453) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6825988040676109197061877973600220872722152741625253516812772089304720475141922639907092971396453 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH2)) = N3.frac (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH2)) = q11EdgeS001G038082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 1 4 q11EdgeS001G038082P01AtanH2 q11EdgeS001G038082P01AtanH1 q11EdgeS001G038082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f3a35bb3c5f776a3 : q11EdgeS001G038082P01AtanH0 = N3.frac (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanH0_exact : hsum (-q11EdgeS001G038082P01AtanDown ^ 2) 0 6 = q11EdgeS001G038082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge8 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (-5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P01AtanH0 = N3.frac (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3a35bb3c5f776a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P01AtanH1 = N3.frac (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_de98dad5507fde35
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-5593269902428778593321 : Int) * (2460239038447975035969188192652232471493401570580308695772020284945359062801497912636614117440348827 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-13760780966531377395672960088299302327054862583603589259497312573753411558439694727561484378699441525956467617168612384467 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH1) = N3.frac (-13760780966531377395672960088299302327054862583603589259497312573753411558439694727561484378699441525956467617168612384467) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-13760780966531377395672960088299302327054862583603589259497312573753411558439694727561484378699441525956467617168612384467 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH1)) = N3.frac (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P01AtanDown ^ 2)) * q11EdgeS001G038082P01AtanH1)) = q11EdgeS001G038082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P01AtanDown ^ 2) 0 5 q11EdgeS001G038082P01AtanH1 q11EdgeS001G038082P01AtanH0 q11EdgeS001G038082P01AtanH1_exact hBridge33
theorem q11EdgeS001G038082P01AtanP0_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_db47ebcf5994f58d : q11EdgeS001G038082P01AtanP1 = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP1_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP1 = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db47ebcf5994f58d
  have hBridge2 : q11EdgeS001G038082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP0 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5593269902428778593321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5593269902428778593321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP0 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 0 q11EdgeS001G038082P01AtanP0 q11EdgeS001G038082P01AtanP1 q11EdgeS001G038082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_60d9ba7d1dd10aa1 : q11EdgeS001G038082P01AtanP2 = N3.frac (31284668201415638405472346131174335505809041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP2_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP2 = N3.frac (31284668201415638405472346131174335505809041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d9ba7d1dd10aa1
  have hBridge2 : q11EdgeS001G038082P01AtanP1 = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_db47ebcf5994f58d
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5593269902428778593321 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (31284668201415638405472346131174335505809041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP1 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (31284668201415638405472346131174335505809041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31284668201415638405472346131174335505809041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (31284668201415638405472346131174335505809041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP1 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 1 q11EdgeS001G038082P01AtanP1 q11EdgeS001G038082P01AtanP2 q11EdgeS001G038082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_2a734ae1e2ee4ba1 : q11EdgeS001G038082P01AtanP3 = N3.frac (174983593058448760109360962245173170702182203308781687624024015161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP3_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP3 = N3.frac (174983593058448760109360962245173170702182203308781687624024015161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a734ae1e2ee4ba1
  have hBridge2 : q11EdgeS001G038082P01AtanP2 = N3.frac (31284668201415638405472346131174335505809041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_60d9ba7d1dd10aa1
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31284668201415638405472346131174335505809041 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (174983593058448760109360962245173170702182203308781687624024015161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP2 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (174983593058448760109360962245173170702182203308781687624024015161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (174983593058448760109360962245173170702182203308781687624024015161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (174983593058448760109360962245173170702182203308781687624024015161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP2 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 2 q11EdgeS001G038082P01AtanP2 q11EdgeS001G038082P01AtanP3 q11EdgeS001G038082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6d8cdff3715aeedf : q11EdgeS001G038082P01AtanP4 = N3.frac (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP4_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP4 = N3.frac (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d8cdff3715aeedf
  have hBridge2 : q11EdgeS001G038082P01AtanP3 = N3.frac (174983593058448760109360962245173170702182203308781687624024015161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a734ae1e2ee4ba1
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (174983593058448760109360962245173170702182203308781687624024015161 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP3 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP3 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 3 q11EdgeS001G038082P01AtanP3 q11EdgeS001G038082P01AtanP4 q11EdgeS001G038082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f23a7d20c53fd4c0 : q11EdgeS001G038082P01AtanP5 = N3.frac (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP5_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP5 = N3.frac (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f23a7d20c53fd4c0
  have hBridge2 : q11EdgeS001G038082P01AtanP4 = N3.frac (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6d8cdff3715aeedf
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (978730464472666795614762858073733811982140265542784520635999259950926436168255957339681 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP4 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP4 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 4 q11EdgeS001G038082P01AtanP4 q11EdgeS001G038082P01AtanP5 q11EdgeS001G038082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_883c4df223f2f3ba : q11EdgeS001G038082P01AtanP6 = N3.frac (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanP6_exact : (q11EdgeS001G038082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P01AtanP6 = N3.frac (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_883c4df223f2f3ba
  have hBridge2 : q11EdgeS001G038082P01AtanP5 = N3.frac (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f23a7d20c53fd4c0
  have hBridge3 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (74788166861 : Int) * (74788166861 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5593269902428778593321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P01AtanDown ^ 2) = (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanDown) := pow_two q11EdgeS001G038082P01AtanDown
  have hBridge10 : (q11EdgeS001G038082P01AtanDown ^ 2) = N3.frac (5593269902428778593321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5474303649525106161383837715608555657025285260402641550379181111677507891390985502811210214243248604554870601 : Int) * (5593269902428778593321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P01AtanP5 * (q11EdgeS001G038082P01AtanDown ^ 2)) = N3.frac (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P01AtanP5 * (q11EdgeS001G038082P01AtanDown ^ 2)) = q11EdgeS001G038082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P01AtanDown ^ 2) 5 q11EdgeS001G038082P01AtanP5 q11EdgeS001G038082P01AtanP6 q11EdgeS001G038082P01AtanP5_exact hBridge19
def q11EdgeS001G038082P01AtanSeries : QI := ⟨((10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Rat) / (45045 * 2 ^ 520)), ((10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P01AtanShifted : QI := ⟨((10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Rat) / (45045 * 2 ^ 520)), ((10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P01AtanPositive : QI := ⟨((4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082P01AtanValue : QI := ⟨((206554459951 : Rat) / 137438953472), ((826217839805 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_624185ae371662c0 : q11EdgeS001G038082P01AtanSeries.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b6cd5dfe3c0c0a5d : q11EdgeS001G038082P01AtanSeries.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanSeries_exact : atser q11EdgeS001G038082P01AtanRatio = q11EdgeS001G038082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P01AtanRatio q11EdgeS001G038082P01AtanDown q11EdgeS001G038082P01AtanUp q11EdgeS001G038082P01AtanH0 q11EdgeS001G038082P01AtanP6 q11EdgeS001G038082P01AtanSeries
    q11EdgeS001G038082P01AtanDown_exact q11EdgeS001G038082P01AtanUp_exact q11EdgeS001G038082P01AtanH0_exact q11EdgeS001G038082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01AtanDown = N3.frac (74788166861) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P01AtanUp = N3.frac (37394083431) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P01AtanH0 = N3.frac (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f3a35bb3c5f776a3
  have hBridge7 : q11EdgeS001G038082P01AtanP6 = N3.frac (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_883c4df223f2f3ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (74788166861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74788166861 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (74788166861 : Int) * (8933735046604606885762086970902136842225375709569655882698737357839590598729915044664159664736978144399448023268401452163373 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (668137667357428951263684525527423061857807029135711698657623412512121568169739781032697440712694939140256071400493818393129049356582153 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) = N3.frac (668137667357428951263684525527423061857807029135711698657623412512121568169739781032697440712694939140256071400493818393129049356582153) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (74788166861 : Int) * (30619257839644797104078365773517121916574545440066166130314690225396877450513658967257782089437028733253105015260284711655957855921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) = N3.frac (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat)) = N3.frac (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((668137667357428951263684525527423061857807029135711698657623412512121568169739781032697440712694939140256071400493818393129049356582153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) - ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat))) = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((668137667357428951263684525527423061857807029135711698657623412512121568169739781032697440712694939140256071400493818393129049356582153 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2289958164471337466790302403089989848737257225916895107434521723016507370717383797002923942505593730454584677227642124361693047753403544833981 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10500475402631329363049010950950482246323121268600727054108896375498995953077162597638740567694963473736370258176905056929307126828298932425777512902832795944229 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) + ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat))) = N3.frac (10500475402631329363049010950950482246323121268600727054108896375498995953077162597638740567694963473736370258176905056929307126828298932425777512902832795944229) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((37394083431 : Int) * 1099511627776 - (74788166861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082P01AtanUp - q11EdgeS001G038082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10500475402631329363049010950950482246323121268600727054108896375498995953077162597638740567694963473736370258176905056929307126828298932425777512902832795944229 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) + ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P01AtanUp - q11EdgeS001G038082P01AtanDown)) = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P01AtanSeries.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624185ae371662c0
  have hBridge52 : q11EdgeS001G038082P01AtanSeries.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cd5dfe3c0c0a5d
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) - ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat))) = q11EdgeS001G038082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanH0) + ((q11EdgeS001G038082P01AtanDown * q11EdgeS001G038082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P01AtanUp - q11EdgeS001G038082P01AtanDown)) = q11EdgeS001G038082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6a8a6244c39cf9f4 : q11EdgeS001G038082P01AtanShifted.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_457c478b08311f7e : q11EdgeS001G038082P01AtanShifted.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanShifted_exact : atanS q11EdgeS001G038082P01AtanReduced = q11EdgeS001G038082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P01AtanReduced q11EdgeS001G038082P01AtanRatio q11EdgeS001G038082P01AtanIndex q11EdgeS001G038082P01AtanSeries q11EdgeS001G038082P01AtanShifted
    q11EdgeS001G038082P01AtanIndex_exact q11EdgeS001G038082P01AtanRatio_exact q11EdgeS001G038082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01AtanSeries.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_624185ae371662c0
  have hBridge5 : q11EdgeS001G038082P01AtanSeries.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6cd5dfe3c0c0a5d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P01AtanSeries.lo) = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P01AtanSeries.hi) = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P01AtanShifted.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8a6244c39cf9f4
  have hBridge17 : q11EdgeS001G038082P01AtanShifted.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_457c478b08311f7e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P01AtanSeries.lo) = q11EdgeS001G038082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P01AtanSeries.hi) = q11EdgeS001G038082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_29f0303115a463b9 : q11EdgeS001G038082P01AtanPositive.lo = N3.frac (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5696b413739d1c7c : q11EdgeS001G038082P01AtanPositive.hi = N3.frac (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P01AtanPositive_exact : atanP q11EdgeS001G038082P01AtanMagnitude = q11EdgeS001G038082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P01AtanMagnitude q11EdgeS001G038082P01AtanReduced q11EdgeS001G038082P01AtanShifted q11EdgeS001G038082P01AtanPositive
    q11EdgeS001G038082P01AtanReduced_exact q11EdgeS001G038082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01AtanMagnitude = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12325435512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12325435512499999999 rfl
  have hInt7 : (1 : Int) * 12325435512500000000 < (181204597358399777969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168879161845899777968 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P01AtanShifted.lo = N3.frac (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a8a6244c39cf9f4
  have hBridge24 : q11EdgeS001G038082P01AtanShifted.hi = N3.frac (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_457c478b08311f7e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10500475402771948526497994821013066293539154444843172657445240000989446678323487467613876910053282662148865254017799461041670888156624386490251053714454636922149 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P01AtanShifted.hi) = N3.frac (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (10500475402631313493638931164581837389527467854971075304916320771415901431841622093242661496225250243473448694412353006657493939268377105892956581816267096455899 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P01AtanShifted.lo) = N3.frac (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P01AtanPositive.lo = N3.frac (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f0303115a463b9
  have hBridge46 : q11EdgeS001G038082P01AtanPositive.hi = N3.frac (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5696b413739d1c7c
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P01AtanShifted.hi) = q11EdgeS001G038082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P01AtanShifted.lo) = q11EdgeS001G038082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P01AtanValue_exact : atanI q11EdgeS001G038082P01AtanArgument = q11EdgeS001G038082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P01AtanArgument q11EdgeS001G038082P01AtanMagnitude q11EdgeS001G038082P01AtanPositive q11EdgeS001G038082P01AtanValue
    q11EdgeS001G038082P01AtanMagnitude_exact q11EdgeS001G038082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01AtanArgument = N3.frac (181204597358399777969) (12325435512500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12325435512500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12325435512499999999 rfl
  have hInt7 : (0 : Int) * 12325435512500000000 ≤ (181204597358399777969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181204597358399777969 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P01AtanPositive.lo = N3.frac (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_29f0303115a463b9
  have hBridge10 : q11EdgeS001G038082P01AtanPositive.hi = N3.frac (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5696b413739d1c7c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1652435679608 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2514426486625668049516568293047526293170439020831329161710574514966548413988228250722548660643415572704325141921869647239336856582214245211193265870170896320112748749737951232 rfl
  have hInt13 : (4431993921658515773047167982069259914974083232463296233486025856184791858145528597512118129579549563075562880343579265636469539835785217862047984969101463313671864164935061807 : Int) * 1099511627776 < ((1652435679608 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 434571112027966161178314304824457783061533798448867907134922678551258523192743055771789365532991482472908671808649220732866969839973905390550404635097942079887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P01AtanPositive.lo) = N3.frac (1652435679608) 1099511627776 := root129_rdn_cert (1652435679608 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1652435679610 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2514759308488830240958193765330764336470157498681252829764059707989993594204706325338842752848575422067884848063660339974944537817792365469306822362984343225878453218101428223 rfl
  have hInt17 : (4431993921661198173438405730843458202757516877589804006813065069600146266922714025953523376229642660015509404146135008004339064405388573626875710794827126136730822080449687249 : Int) * 1099511627776 ≤ (1652435679610 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 434238290164803969736688832541219739761815320598944239081437485527813342976264981155495273327831633109348965666858527997259288604395785132436848142284495174121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082P01AtanPositive.hi) = N3.frac (1652435679610) 1099511627776 := root129_rup_cert (1652435679610 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P01AtanValue.lo = N3.frac (206554459951) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G038082P01AtanValue.hi = N3.frac (826217839805) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1652435679608 : Int) * 137438953472 = (206554459951 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P01AtanPositive.lo) = q11EdgeS001G038082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1652435679610 : Int) * 549755813888 = (826217839805 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P01AtanPositive.hi) = q11EdgeS001G038082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P01 : EV := ⟨⟨((-425350420569 : Rat) / 1099511627776), ((-212675210283 : Rat) / 549755813888)⟩, ⟨((1553535088669 : Rat) / 2199023255552), ((1553535088671 : Rat) / 2199023255552)⟩, ⟨((206554459951 : Rat) / 137438953472), ((826217839805 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082P01AtU_exact : edge q11EdgeS001G038082P01U q11EdgeS001G038082Y = q11EdgeS001G038082P01 := by
  refine q11Edge082_exact q11EdgeS001G038082P01U q11EdgeS001G038082Y q11EdgeS001G038082P01LogArgument q11EdgeS001G038082P01AtanArgument q11EdgeS001G038082P01LogValue q11EdgeS001G038082P01AtanValue q11EdgeS001G038082P01
    q11EdgeS001G038082P01LogArgument_exact q11EdgeS001G038082P01AtanArgument_exact q11EdgeS001G038082P01LogValue_exact q11EdgeS001G038082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P01U = N3.frac (1268432181508798445783) (627271170013712022500) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (627271170013712022500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 627271170013712022499 rfl
  have hInt18 : (0 : Int) * 627271170013712022500 ≤ (1268432181508798445783 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1268432181508798445783 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P01LogValue.lo = N3.frac (1553535088669) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082P01LogValue.hi = N3.frac (1553535088671) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1553535088669 : Int) * (2199023255552 : Int) = (1553535088669 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) = N3.frac (1553535088669) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1553535088671 : Int) * (2199023255552 : Int) = (1553535088671 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) = N3.frac (1553535088671) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P01AtanValue.lo = N3.frac (206554459951) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G038082P01AtanValue.hi = N3.frac (826217839805) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1553535088669 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645488166883 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) - (1 : Rat)) = N3.frac (-645488166883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1268432181508798445783 : Int) * (-645488166883 : Int) * (1379383890397465092198152273920000 : Int) = (-818757963657519037904388131604389 : Int) * 627271170013712022500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) - (1 : Rat))) = N3.frac (-818757963657519037904388131604389) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (206554459951 : Int) * (538821832186509801639903232 : Int) = (111381973322607505432578125 : Int) * 250908468005484809 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.lo) = N3.frac (111381973322607505432578125) (538821832186509801639903232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (106106453107497314784473251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-818757963657519037904388131604389 : Int) * 538821832186509801639903232 + (111381973322607505432578125 : Int) * 1379383890397465092198152273920000) * (106106453107497314784473251840000 : Int) = (-41047700919357217230537548584953 : Int) * 1379383890397465092198152273920000 * 538821832186509801639903232 := rfl
  have hBridge57 : ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.lo)) = N3.frac (-41047700919357217230537548584953) (106106453107497314784473251840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1553535088671 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-645488166881 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) - (1 : Rat)) = N3.frac (-645488166881) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (627271170013712022500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1268432181508798445783 : Int) * (-645488166881 : Int) * (1379383890397465092198152273920000 : Int) = (-818757963654982173541370534712823 : Int) * 627271170013712022500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) - (1 : Rat))) = N3.frac (-818757963654982173541370534712823) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (826217839805 : Int) * (2155287328746039206559612928 : Int) = (445527893290969259533984375 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.hi) = N3.frac (445527893290969259533984375) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (106106453107497314784473251840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-818757963654982173541370534712823 : Int) * 2155287328746039206559612928 + (445527893290969259533984375 : Int) * 1379383890397465092198152273920000) * (106106453107497314784473251840000 : Int) = (-41047700919135526726124656516371 : Int) * 1379383890397465092198152273920000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.hi)) = N3.frac (-41047700919135526726124656516371) (106106453107497314784473251840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (106106453107497314784473251840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-425350420569 : Int) * 106106453107497314784473251840000 ≤ (-41047700919357217230537548584953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53994185851904561144694646505472 rfl
  have hInt80 : (-41047700919357217230537548584953 : Int) * 1099511627776 < ((-425350420569 : Int)+1) * 106106453107497314784473251840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52112267255592753639778605334527 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.lo))) = N3.frac (-425350420569) 1099511627776 := root129_rdn_cert (-425350420569 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (106106453107497314784473251840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-425350420566 : Int)-1) * 106106453107497314784473251840000 < (-41047700919135526726124656516371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85532567006411401102142790959103 rfl
  have hInt84 : (-41047700919135526726124656516371 : Int) * 1099511627776 ≤ (-425350420566 : Int) * 106106453107497314784473251840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20573886101085913682330460880896 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.hi))) = N3.frac (-425350420566) 1099511627776 := root129_rup_cert (-425350420566 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P01.g.lo = N3.frac (-425350420569) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-425350420569 : Int) * 1099511627776 = (-425350420569 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.lo))) = q11EdgeS001G038082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P01.g.hi = N3.frac (-212675210283) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-425350420566 : Int) * 549755813888 = (-212675210283 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P01AtanValue.hi))) = q11EdgeS001G038082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P01.l.lo = N3.frac (1553535088669) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1553535088669 : Int) * 2199023255552 = (1553535088669 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.lo) = q11EdgeS001G038082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P01.l.hi = N3.frac (1553535088671) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1553535088671 : Int) * 2199023255552 = (1553535088671 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P01LogValue.hi) = q11EdgeS001G038082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P01.a.lo = N3.frac (206554459951) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (206554459951 : Int) * 137438953472 = (206554459951 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G038082P01AtanValue.lo = q11EdgeS001G038082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P01.a.hi = N3.frac (826217839805) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (826217839805 : Int) * 549755813888 = (826217839805 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082P01AtanValue.hi = q11EdgeS001G038082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P01_exact : edge (q11EdgeS001G038082X - pinnedEdge 1) q11EdgeS001G038082Y = q11EdgeS001G038082P01 := by
  rw [q11EdgeS001G038082P01U_exact]
  exact q11EdgeS001G038082P01AtU_exact

end Li2Lean.P0.Q11Data
end
