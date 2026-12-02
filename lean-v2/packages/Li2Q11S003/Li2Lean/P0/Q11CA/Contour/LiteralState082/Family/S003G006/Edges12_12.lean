/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G006.Coordinates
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
def q11EdgeS003G006082F03U : Rat := ((29690665074046308624429 : Rat) / 5047365536463761605000)
def q11EdgeS003G006082F03LogArgument : Rat := ((882777540588041354355822831474188506175576041 : Rat) / 25475898858682115980209165386272176025000000)
def q11EdgeS003G006082F03AtanArgument : Rat := ((29690665074046308624429 : Rat) / 1114427229050000000000)
theorem q11EdgeS003G006082F03U_exact : q11EdgeS003G006082X + frequencyEdge 3 = q11EdgeS003G006082F03U := by
  have hBridge1 : q11EdgeS003G006082X = N3.frac (12024885696423143006929) (5047365536463761605000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024885696423143006929 : Int) * 2 + (7 : Int) * 5047365536463761605000) * (5047365536463761605000 : Int) = (29690665074046308624429 : Int) * 5047365536463761605000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G006082X + frequencyEdge 3) = N3.frac (29690665074046308624429) (5047365536463761605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G006082F03U = N3.frac (29690665074046308624429) (5047365536463761605000) := rfl
  have hInt9 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29690665074046308624429 : Int) * 5047365536463761605000 = (29690665074046308624429 : Int) * 5047365536463761605000 := rfl
  have hBridge12 : (q11EdgeS003G006082X + frequencyEdge 3) = q11EdgeS003G006082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G006082F03LogArgument_exact : q11EdgeS003G006082F03U ^ 2 + q11EdgeS003G006082Y ^ 2 = q11EdgeS003G006082F03LogArgument := by
  have hBridge1 : q11EdgeS003G006082F03U = N3.frac (29690665074046308624429) (5047365536463761605000) := rfl
  have hInt2 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29690665074046308624429 : Int) * (29690665074046308624429 : Int) * (25475898858682115980209165386272176025000000 : Int) = (881535592539193293191920331474188506175576041 : Int) * 5047365536463761605000 * 5047365536463761605000 := rfl
  have hBridge6 : (q11EdgeS003G006082F03U * q11EdgeS003G006082F03U) = N3.frac (881535592539193293191920331474188506175576041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03U ^ 2) = (q11EdgeS003G006082F03U * q11EdgeS003G006082F03U) := pow_two q11EdgeS003G006082F03U
  have hBridge8 : (q11EdgeS003G006082F03U ^ 2) = N3.frac (881535592539193293191920331474188506175576041) (25475898858682115980209165386272176025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt10 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (222885445810000000 : Int) * (222885445810000000 : Int) * (1019035954347284639208366615450887041 : Int) = (49677921953922446556100000000000000 : Int) * 1009473107292752321 * 1009473107292752321 := rfl
  have hBridge14 : (q11EdgeS003G006082Y * q11EdgeS003G006082Y) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G006082Y ^ 2) = (q11EdgeS003G006082Y * q11EdgeS003G006082Y) := pow_two q11EdgeS003G006082Y
  have hBridge16 : (q11EdgeS003G006082Y ^ 2) = N3.frac (49677921953922446556100000000000000) (1019035954347284639208366615450887041) := hBridge15.trans hBridge14
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019035954347284639208366615450887041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((881535592539193293191920331474188506175576041 : Int) * 1019035954347284639208366615450887041 + (49677921953922446556100000000000000 : Int) * 25475898858682115980209165386272176025000000) * (25475898858682115980209165386272176025000000 : Int) = (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 * 1019035954347284639208366615450887041 := rfl
  have hBridge21 : ((q11EdgeS003G006082F03U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G006082F03LogArgument = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := rfl
  have hInt23 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 = (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 := rfl
  have hBridge26 : ((q11EdgeS003G006082F03U ^ 2) + (q11EdgeS003G006082Y ^ 2)) = q11EdgeS003G006082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G006082F03AtanArgument_exact : q11EdgeS003G006082F03U / q11EdgeS003G006082Y = q11EdgeS003G006082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G006082F03U = N3.frac (29690665074046308624429) (5047365536463761605000) := rfl
  have hBridge2 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
  have hInt3 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (222885445810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29690665074046308624429 : Int) * 1009473107292752321 * (1114427229050000000000 : Int) = (29690665074046308624429 : Int) * 5047365536463761605000 * (222885445810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G006082F03U / q11EdgeS003G006082Y) = N3.frac (29690665074046308624429) (1114427229050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G006082F03AtanArgument = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hInt10 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29690665074046308624429 : Int) * 1114427229050000000000 = (29690665074046308624429 : Int) * 1114427229050000000000 := rfl
  have hBridge13 : (q11EdgeS003G006082F03U / q11EdgeS003G006082Y) = q11EdgeS003G006082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G006082F03LogK : Int := 5
def q11EdgeS003G006082F03LogDown : Rat := ((1190615707025 : Rat) / 1099511627776)
def q11EdgeS003G006082F03LogUp : Rat := ((595307853513 : Rat) / 549755813888)
def q11EdgeS003G006082F03LogY : Rat := ((91104079249 : Rat) / 2290127334801)
theorem q11EdgeS003G006082F03LogK_exact : logRed q11EdgeS003G006082F03LogArgument = q11EdgeS003G006082F03LogK := by
  have hBridge1 : q11EdgeS003G006082F03LogArgument = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := rfl
  have hInt2 : (25475898858682115980209165386272176025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1337228435424100242337267005650310973801561 : Int) * 882777540588041354355822831474188506175576041 + (-46336941278355679707331572224205979463205072 : Int) * 25475898858682115980209165386272176025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G006082F03LogArgument.num = (882777540588041354355822831474188506175576041 : Int) ∧ q11EdgeS003G006082F03LogArgument.den = (25475898858682115980209165386272176025000000 : Nat) := N3.canonical hInt2 (1337228435424100242337267005650310973801561) (-46336941278355679707331572224205979463205072) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 882777540588041354355822831474188506175576041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (882777540588041354355822831474188506175576041 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 882777540588041354355822831474188506175576041 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25475898858682115980209165386272176025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25475898858682115980209165386272176025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25475898858682115980209165386272176025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (882777540588041354355822831474188506175576041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G006082F03LogArgument / pow2z (5 : Int)) = N3.frac (882777540588041354355822831474188506175576041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (815228763477827711366693292360709632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815228763477827711366693292360709632799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (882777540588041354355822831474188506175576041 : Int) * 3 ≤ (4 : Int) * 815228763477827711366693292360709632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612582432147186782399304675020273012673271877 rfl
  have hBridge42 : (q11EdgeS003G006082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (815228763477827711366693292360709632800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 815228763477827711366693292360709632799999999 rfl
  have hInt45 : (2 : Int) * 815228763477827711366693292360709632800000000 ≤ (882777540588041354355822831474188506175576041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017875094808468640334081909701146252926728123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G006082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G006082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G006082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 882777540588041354355822831474188506175576041 : Int) - (Nat.log2 25475898858682115980209165386272176025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G006082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G006082F03LogDown_exact : rdn (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK) = q11EdgeS003G006082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogArgument = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882777540588041354355822831474188506175576041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK) = N3.frac (882777540588041354355822831474188506175576041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815228763477827711366693292360709632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190615707025 : Int) * 815228763477827711366693292360709632800000000 ≤ (882777540588041354355822831474188506175576041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 780919287381226017678999366877310874375714816 rfl
  have hInt18 : (882777540588041354355822831474188506175576041 : Int) * 1099511627776 < ((1190615707025 : Int)+1) * 815228763477827711366693292360709632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34309476096601693687693925483398758424285183 rfl
  have hBridge19 : (rdn (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK)) = N3.frac (1190615707025) 1099511627776 := root129_rdn_cert (1190615707025 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F03LogDown = N3.frac (1190615707025) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190615707025 : Int) * 1099511627776 = (1190615707025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK)) = q11EdgeS003G006082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F03LogUp_exact : rup (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK) = q11EdgeS003G006082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G006082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G006082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G006082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogArgument = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := rfl
  have hInt10 : (25475898858682115980209165386272176025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (815228763477827711366693292360709632800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (882777540588041354355822831474188506175576041 : Int) * 1 * (815228763477827711366693292360709632800000000 : Int) = (882777540588041354355822831474188506175576041 : Int) * 25475898858682115980209165386272176025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK) = N3.frac (882777540588041354355822831474188506175576041) (815228763477827711366693292360709632800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (815228763477827711366693292360709632800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190615707026 : Int)-1) * 815228763477827711366693292360709632800000000 < (882777540588041354355822831474188506175576041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780919287381226017678999366877310874375714815 rfl
  have hInt18 : (882777540588041354355822831474188506175576041 : Int) * 1099511627776 ≤ (1190615707026 : Int) * 815228763477827711366693292360709632800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34309476096601693687693925483398758424285184 rfl
  have hBridge19 : (rup (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK)) = N3.frac (1190615707026) 1099511627776 := root129_rup_cert (1190615707026 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G006082F03LogUp = N3.frac (595307853513) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190615707026 : Int) * 549755813888 = (595307853513 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G006082F03LogArgument / pow2z q11EdgeS003G006082F03LogK)) = q11EdgeS003G006082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G006082F03LogY_exact : logCoordinate q11EdgeS003G006082F03LogDown = q11EdgeS003G006082F03LogY := by
  have hBridge1 : q11EdgeS003G006082F03LogDown = N3.frac (1190615707025) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1190615707025 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (91104079249 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G006082F03LogDown - (1 : Rat)) = N3.frac (91104079249) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1190615707025 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2290127334801 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G006082F03LogDown + (1 : Rat)) = N3.frac (2290127334801) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91104079249 : Int) * 1099511627776 * (2290127334801 : Int) = (91104079249 : Int) * 1099511627776 * (2290127334801 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G006082F03LogDown - (1 : Rat)) / (q11EdgeS003G006082F03LogDown + (1 : Rat))) = N3.frac (91104079249) (2290127334801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G006082F03LogDown = ((q11EdgeS003G006082F03LogDown - (1 : Rat)) / (q11EdgeS003G006082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G006082F03LogDown = N3.frac (91104079249) (2290127334801) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt23 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91104079249 : Int) * 2290127334801 = (91104079249 : Int) * 2290127334801 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G006082F03LogDown = q11EdgeS003G006082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G006082F03LogH0 : Rat := ((509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404 : Rat) / 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795)
def q11EdgeS003G006082F03LogH1 : Rat := ((32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609 : Rat) / 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795)
def q11EdgeS003G006082F03LogH2 : Rat := ((3706965146015427795269102321575578990906723058264125165589331343091584653344 : Rat) / 18513872039332730873953809947960794403433335912191005227941268935472766462795)
def q11EdgeS003G006082F03LogH3 : Rat := ((100982210856405980780429652526271493147175062844157 : Rat) / 706005350539946116043969354661499372883852671866159)
def q11EdgeS003G006082F03LogH4 : Rat := ((2139489440182678505720060 : Rat) / 19230505101876682334268537)
def q11EdgeS003G006082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F03LogP1 : Rat := ((8299953255808072404001 : Rat) / 5244683209602731545709601)
def q11EdgeS003G006082F03LogP2 : Rat := ((68889224048599021385380530956617955360808001 : Rat) / 27506701969088809715998806025772702839630623579201)
def q11EdgeS003G006082F03LogP3 : Rat := ((571777339432261206624118660593989917514679138758922681705865212001 : Rat) / 144263937968826474342497220373720475870909111004085755022918978717969608801)
def q11EdgeS003G006082F03LogP4 : Rat := ((4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001 : Rat) / 756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401)
def q11EdgeS003G006082F03LogP5 : Rat := ((39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001 : Rat) / 3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001)
def q11EdgeS003G006082F03LogP6 : Rat := ((326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001 : Rat) / 20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601)
theorem q11EdgeS003G006082F03LogH6_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 6 0 = q11EdgeS003G006082F03LogH6 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G006082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G006082F03LogH5_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 5 1 = q11EdgeS003G006082F03LogH5 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5244683209602731545709601 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH6)) = q11EdgeS003G006082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 5 0 q11EdgeS003G006082F03LogH6 q11EdgeS003G006082F03LogH5 q11EdgeS003G006082F03LogH6_exact hBridge32
theorem q11EdgeS003G006082F03LogH4_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 4 2 = q11EdgeS003G006082F03LogH4 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH4 = N3.frac (2139489440182678505720060) (19230505101876682334268537) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57691515305630047002805611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (1 : Int) * (57691515305630047002805611 : Int) = (8299953255808072404001 : Int) * 5244683209602731545709601 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH5) = N3.frac (8299953255808072404001) (57691515305630047002805611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57691515305630047002805611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19230505101876682334268537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57691515305630047002805611 + (8299953255808072404001 : Int) * 9) * (19230505101876682334268537 : Int) = (2139489440182678505720060 : Int) * 9 * 57691515305630047002805611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH5)) = N3.frac (2139489440182678505720060) (19230505101876682334268537) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19230505101876682334268537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19230505101876682334268537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2139489440182678505720060 : Int) * 19230505101876682334268537 = (2139489440182678505720060 : Int) * 19230505101876682334268537 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH5)) = q11EdgeS003G006082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 4 1 q11EdgeS003G006082F03LogH5 q11EdgeS003G006082F03LogH4 q11EdgeS003G006082F03LogH5_exact hBridge32
theorem q11EdgeS003G006082F03LogH3_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 3 3 = q11EdgeS003G006082F03LogH3 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH3 = N3.frac (100982210856405980780429652526271493147175062844157) (706005350539946116043969354661499372883852671866159) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH4 = N3.frac (2139489440182678505720060) (19230505101876682334268537) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19230505101876682334268537 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100857907219992302291995622094499910411978953123737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (2139489440182678505720060 : Int) * (100857907219992302291995622094499910411978953123737 : Int) = (17757662344811212633432918824511819313729960060 : Int) * 5244683209602731545709601 * 19230505101876682334268537 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH4) = N3.frac (17757662344811212633432918824511819313729960060) (100857907219992302291995622094499910411978953123737) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100857907219992302291995622094499910411978953123737 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (706005350539946116043969354661499372883852671866159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100857907219992302291995622094499910411978953123737 + (17757662344811212633432918824511819313729960060 : Int) * 7) * (706005350539946116043969354661499372883852671866159 : Int) = (100982210856405980780429652526271493147175062844157 : Int) * 7 * 100857907219992302291995622094499910411978953123737 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH4)) = N3.frac (100982210856405980780429652526271493147175062844157) (706005350539946116043969354661499372883852671866159) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (706005350539946116043969354661499372883852671866159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (706005350539946116043969354661499372883852671866159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100982210856405980780429652526271493147175062844157 : Int) * 706005350539946116043969354661499372883852671866159 = (100982210856405980780429652526271493147175062844157 : Int) * 706005350539946116043969354661499372883852671866159 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH4)) = q11EdgeS003G006082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 3 2 q11EdgeS003G006082F03LogH4 q11EdgeS003G006082F03LogH3 q11EdgeS003G006082F03LogH4_exact hBridge32
theorem q11EdgeS003G006082F03LogH2_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 2 4 = q11EdgeS003G006082F03LogH2 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH2 = N3.frac (3706965146015427795269102321575578990906723058264125165589331343091584653344) (18513872039332730873953809947960794403433335912191005227941268935472766462795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH3 = N3.frac (100982210856405980780429652526271493147175062844157) (706005350539946116043969354661499372883852671866159) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (706005350539946116043969354661499372883852671866159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3702774407866546174790761989592158880686667182438201045588253787094553292559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (100982210856405980780429652526271493147175062844157 : Int) * (3702774407866546174790761989592158880686667182438201045588253787094553292559 : Int) = (838147629776324095668066396684022044011175165184824000215511199406272157 : Int) * 5244683209602731545709601 * 706005350539946116043969354661499372883852671866159 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH3) = N3.frac (838147629776324095668066396684022044011175165184824000215511199406272157) (3702774407866546174790761989592158880686667182438201045588253787094553292559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3702774407866546174790761989592158880686667182438201045588253787094553292559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18513872039332730873953809947960794403433335912191005227941268935472766462795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3702774407866546174790761989592158880686667182438201045588253787094553292559 + (838147629776324095668066396684022044011175165184824000215511199406272157 : Int) * 5) * (18513872039332730873953809947960794403433335912191005227941268935472766462795 : Int) = (3706965146015427795269102321575578990906723058264125165589331343091584653344 : Int) * 5 * 3702774407866546174790761989592158880686667182438201045588253787094553292559 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH3)) = N3.frac (3706965146015427795269102321575578990906723058264125165589331343091584653344) (18513872039332730873953809947960794403433335912191005227941268935472766462795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18513872039332730873953809947960794403433335912191005227941268935472766462795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18513872039332730873953809947960794403433335912191005227941268935472766462795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3706965146015427795269102321575578990906723058264125165589331343091584653344 : Int) * 18513872039332730873953809947960794403433335912191005227941268935472766462795 = (3706965146015427795269102321575578990906723058264125165589331343091584653344 : Int) * 18513872039332730873953809947960794403433335912191005227941268935472766462795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH3)) = q11EdgeS003G006082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 2 3 q11EdgeS003G006082F03LogH3 q11EdgeS003G006082F03LogH2 q11EdgeS003G006082F03LogH3_exact hBridge32
theorem q11EdgeS003G006082F03LogH1_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 1 5 = q11EdgeS003G006082F03LogH1 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH1 = N3.frac (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609) (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH2 = N3.frac (3706965146015427795269102321575578990906723058264125165589331343091584653344) (18513872039332730873953809947960794403433335912191005227941268935472766462795) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18513872039332730873953809947960794403433335912191005227941268935472766462795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (3706965146015427795269102321575578990906723058264125165589331343091584653344 : Int) * (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) = (30767637432837796446649864139646822341798699734018345738305215086939452986960734369060284303629344 : Int) * 5244683209602731545709601 * 18513872039332730873953809947960794403433335912191005227941268935472766462795 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH2) = N3.frac (30767637432837796446649864139646822341798699734018345738305215086939452986960734369060284303629344) (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 + (30767637432837796446649864139646822341798699734018345738305215086939452986960734369060284303629344 : Int) * 3) * (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) = (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609 : Int) * 3 * 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH2)) = N3.frac (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609) (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609 : Int) * 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 = (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609 : Int) * 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH2)) = q11EdgeS003G006082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 1 4 q11EdgeS003G006082F03LogH2 q11EdgeS003G006082F03LogH1 q11EdgeS003G006082F03LogH2_exact hBridge32
theorem q11EdgeS003G006082F03LogH0_exact : hsum (q11EdgeS003G006082F03LogY ^ 2) 0 6 = q11EdgeS003G006082F03LogH0 := by
  have hBridge1 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt2 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge6 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge8 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G006082F03LogH0 = N3.frac (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404) (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G006082F03LogH1 = N3.frac (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609) (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795) := rfl
  have hInt19 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8299953255808072404001 : Int) * (32397232247240123093139390609925335984824220537272858028453091327351636266216833375229068925317227609 : Int) * (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) = (268895513269650933778508999126942531114560951751550247559377192188804546725515493470827919164361079811433434940545119263609 : Int) * 5244683209602731545709601 * 97099393829421855890078222237357067487447265512616519048144358336794090439689617922580025923040794795 := rfl
  have hBridge23 : ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH1) = N3.frac (268895513269650933778508999126942531114560951751550247559377192188804546725515493470827919164361079811433434940545119263609) (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 + (268895513269650933778508999126942531114560951751550247559377192188804546725515493470827919164361079811433434940545119263609 : Int) * 1) * (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) = (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404 : Int) * 1 * 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH1)) = N3.frac (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404) (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404 : Int) * 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 = (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404 : Int) * 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G006082F03LogY ^ 2) * q11EdgeS003G006082F03LogH1)) = q11EdgeS003G006082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 0 5 q11EdgeS003G006082F03LogH1 q11EdgeS003G006082F03LogH0 q11EdgeS003G006082F03LogH1_exact hBridge32
theorem q11EdgeS003G006082F03LogP0_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F03LogP0 := by
  have hBridge1 : q11EdgeS003G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G006082F03LogP1_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F03LogP1 := by
  have hBridge1 : q11EdgeS003G006082F03LogP1 = N3.frac (8299953255808072404001) (5244683209602731545709601) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8299953255808072404001 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 1 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP0 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8299953255808072404001 : Int) * 5244683209602731545709601 = (8299953255808072404001 : Int) * 5244683209602731545709601 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP0 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 0 q11EdgeS003G006082F03LogP0 q11EdgeS003G006082F03LogP1 q11EdgeS003G006082F03LogP0_exact hBridge19
theorem q11EdgeS003G006082F03LogP2_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F03LogP2 := by
  have hBridge1 : q11EdgeS003G006082F03LogP2 = N3.frac (68889224048599021385380530956617955360808001) (27506701969088809715998806025772702839630623579201) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP1 = N3.frac (8299953255808072404001) (5244683209602731545709601) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27506701969088809715998806025772702839630623579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8299953255808072404001 : Int) * (8299953255808072404001 : Int) * (27506701969088809715998806025772702839630623579201 : Int) = (68889224048599021385380530956617955360808001 : Int) * 5244683209602731545709601 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP1 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (68889224048599021385380530956617955360808001) (27506701969088809715998806025772702839630623579201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27506701969088809715998806025772702839630623579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27506701969088809715998806025772702839630623579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68889224048599021385380530956617955360808001 : Int) * 27506701969088809715998806025772702839630623579201 = (68889224048599021385380530956617955360808001 : Int) * 27506701969088809715998806025772702839630623579201 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP1 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 1 q11EdgeS003G006082F03LogP1 q11EdgeS003G006082F03LogP2 q11EdgeS003G006082F03LogP1_exact hBridge19
theorem q11EdgeS003G006082F03LogP3_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F03LogP3 := by
  have hBridge1 : q11EdgeS003G006082F03LogP3 = N3.frac (571777339432261206624118660593989917514679138758922681705865212001) (144263937968826474342497220373720475870909111004085755022918978717969608801) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP2 = N3.frac (68889224048599021385380530956617955360808001) (27506701969088809715998806025772702839630623579201) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (27506701969088809715998806025772702839630623579201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144263937968826474342497220373720475870909111004085755022918978717969608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68889224048599021385380530956617955360808001 : Int) * (8299953255808072404001 : Int) * (144263937968826474342497220373720475870909111004085755022918978717969608801 : Int) = (571777339432261206624118660593989917514679138758922681705865212001 : Int) * 27506701969088809715998806025772702839630623579201 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP2 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (571777339432261206624118660593989917514679138758922681705865212001) (144263937968826474342497220373720475870909111004085755022918978717969608801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144263937968826474342497220373720475870909111004085755022918978717969608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144263937968826474342497220373720475870909111004085755022918978717969608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571777339432261206624118660593989917514679138758922681705865212001 : Int) * 144263937968826474342497220373720475870909111004085755022918978717969608801 = (571777339432261206624118660593989917514679138758922681705865212001 : Int) * 144263937968826474342497220373720475870909111004085755022918978717969608801 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP2 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 2 q11EdgeS003G006082F03LogP2 q11EdgeS003G006082F03LogP3 q11EdgeS003G006082F03LogP2_exact hBridge19
theorem q11EdgeS003G006082F03LogP4_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F03LogP4 := by
  have hBridge1 : q11EdgeS003G006082F03LogP4 = N3.frac (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001) (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP3 = N3.frac (571777339432261206624118660593989917514679138758922681705865212001) (144263937968826474342497220373720475870909111004085755022918978717969608801) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (144263937968826474342497220373720475870909111004085755022918978717969608801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (571777339432261206624118660593989917514679138758922681705865212001 : Int) * (8299953255808072404001 : Int) * (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 : Int) = (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001 : Int) * 144263937968826474342497220373720475870909111004085755022918978717969608801 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP3 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001) (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001 : Int) * 756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 = (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001 : Int) * 756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP3 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 3 q11EdgeS003G006082F03LogP3 q11EdgeS003G006082F03LogP4 q11EdgeS003G006082F03LogP3_exact hBridge19
theorem q11EdgeS003G006082F03LogP5_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F03LogP5 := by
  have hBridge1 : q11EdgeS003G006082F03LogP5 = N3.frac (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001) (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP4 = N3.frac (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001) (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4745725190018073743158404324235451400967212247281159439181011825933909258698323585616001 : Int) * (8299953255808072404001 : Int) * (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 : Int) = (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001 : Int) * 756618653216274201740869264187197928473615055942466382193332662364629276153425594201922279919798401 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP4 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001) (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001 : Int) * 3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 = (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001 : Int) * 3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP4 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 4 q11EdgeS003G006082F03LogP4 q11EdgeS003G006082F03LogP5 q11EdgeS003G006082F03LogP4_exact hBridge19
theorem q11EdgeS003G006082F03LogP6_exact : (q11EdgeS003G006082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F03LogP6 := by
  have hBridge1 : q11EdgeS003G006082F03LogP6 = N3.frac (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001) (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601) := rfl
  have hBridge2 : q11EdgeS003G006082F03LogP5 = N3.frac (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001) (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001) := rfl
  have hBridge3 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hInt4 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge8 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge10 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge9.trans hBridge8
  have hInt11 : (3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39389297242060894236383639329817418650684218520026102764644109823027216743381812519096944839890575072522020001 : Int) * (8299953255808072404001 : Int) * (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 : Int) = (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001 : Int) * 3968225146595625081775977120646619219301237430817250436382618317016815371708462729256458701441979153207009627076628410148001 * 5244683209602731545709601 := rfl
  have hBridge15 : (q11EdgeS003G006082F03LogP5 * (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001) (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001 : Int) * 20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 = (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001 : Int) * 20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 := rfl
  have hBridge19 : (q11EdgeS003G006082F03LogP5 * (q11EdgeS003G006082F03LogY ^ 2)) = q11EdgeS003G006082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03LogY ^ 2) 5 q11EdgeS003G006082F03LogP5 q11EdgeS003G006082F03LogP6 q11EdgeS003G006082F03LogP5_exact hBridge19
def q11EdgeS003G006082F03LogPositive : QI := ⟨((1949071480899 : Rat) / 549755813888), ((487267870225 : Rat) / 137438953472)⟩
theorem q11EdgeS003G006082F03LogPositive_exact : logPos q11EdgeS003G006082F03LogArgument q11EdgeS003G006082F03LogK = q11EdgeS003G006082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G006082F03LogArgument q11EdgeS003G006082F03LogK q11EdgeS003G006082F03LogDown q11EdgeS003G006082F03LogUp q11EdgeS003G006082F03LogY q11EdgeS003G006082F03LogH0 q11EdgeS003G006082F03LogP6 q11EdgeS003G006082F03LogPositive
    q11EdgeS003G006082F03LogDown_exact q11EdgeS003G006082F03LogUp_exact q11EdgeS003G006082F03LogY_exact q11EdgeS003G006082F03LogH0_exact q11EdgeS003G006082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03LogDown = N3.frac (1190615707025) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G006082F03LogUp = N3.frac (595307853513) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G006082F03LogY = N3.frac (91104079249) (2290127334801) := rfl
  have hBridge7 : q11EdgeS003G006082F03LogH0 = N3.frac (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404) (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795) := rfl
  have hBridge8 : q11EdgeS003G006082F03LogP6 = N3.frac (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001) (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1190615707025 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190615707024 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G006082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2290127334801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290127334800 rfl
  have hInt15 : (0 : Int) * 2290127334801 ≤ (91104079249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91104079249 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G006082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91104079249 : Int) * (509524455993041536428362239482109742341440031239965356249995394542680110582644899081383027937551685741377668909774524421590404 : Int) * (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) = (46419756418093669127318233877057242683989523422866839551814097880301350907377364449935926677746289800816014466794981703625858052633926596 : Int) * 2290127334801 * 509255560479771885494583730482982799810325470288213806002436017350491306035919383587912200018387324661566235474833979302326795 := rfl
  have hBridge21 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0) = N3.frac (46419756418093669127318233877057242683989523422866839551814097880301350907377364449935926677746289800816014466794981703625858052633926596) (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (46419756418093669127318233877057242683989523422866839551814097880301350907377364449935926677746289800816014466794981703625858052633926596 : Int) * (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) = (92839512836187338254636467754114485367979046845733679103628195760602701814754728899871853355492579601632028933589963407251716105267853192 : Int) * 1 * 1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) = N3.frac (92839512836187338254636467754114485367979046845733679103628195760602701814754728899871853355492579601632028933589963407251716105267853192) (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47662322000594963908450065101280810666896681233117072367026002752498441087290968483222169044704398191013681349884456890853426819879664662183003199714651268472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91104079249 : Int) * (326929325888235246139785232701490435079195081491884584449361877464509259694720636226755056533332578355345870007110286875216674424001 : Int) * (47662322000594963908450065101280810666896681233117072367026002752498441087290968483222169044704398191013681349884456890853426819879664662183003199714651268472401 : Int) = (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 2290127334801 * 20812083798273412855581008232252479229551192008193622812967530337032102026920855379676702241214051068044772066102327245488203363037809917860976657601 := rfl
  have hBridge31 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) = N3.frac (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249) (47662322000594963908450065101280810666896681233117072367026002752498441087290968483222169044704398191013681349884456890853426819879664662183003199714651268472401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2290127334801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91104079249 : Int) * (91104079249 : Int) * (5244683209602731545709601 : Int) = (8299953255808072404001 : Int) * 2290127334801 * 2290127334801 := rfl
  have hBridge36 : (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) = N3.frac (8299953255808072404001) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G006082F03LogY ^ 2) = (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogY) := pow_two q11EdgeS003G006082F03LogY
  have hBridge38 : (q11EdgeS003G006082F03LogY ^ 2) = N3.frac (8299953255808072404001) (5244683209602731545709601) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5244683209602731545709601 - (8299953255808072404001 : Int) * 1) * (5244683209602731545709601 : Int) = (5236383256346923473305600 : Int) * 1 * 5244683209602731545709601 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2)) = N3.frac (5236383256346923473305600) (5244683209602731545709601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47662322000594963908450065101280810666896681233117072367026002752498441087290968483222169044704398191013681349884456890853426819879664662183003199714651268472401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5244683209602731545709601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47586894176099501963286052454298281024603017095289473552826974630190246575114043619085937862605452164534383248107712529591963371727118464890163792985944856985600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5236383256346923473305600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 5244683209602731545709601 * (47586894176099501963286052454298281024603017095289473552826974630190246575114043619085937862605452164534383248107712529591963371727118464890163792985944856985600 : Int) = (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 47662322000594963908450065101280810666896681233117072367026002752498441087290968483222169044704398191013681349884456890853426819879664662183003199714651268472401 * (5236383256346923473305600 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))) = N3.frac (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249) (47586894176099501963286052454298281024603017095289473552826974630190246575114043619085937862605452164534383248107712529591963371727118464890163792985944856985600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47586894176099501963286052454298281024603017095289473552826974630190246575114043619085937862605452164534383248107712529591963371727118464890163792985944856985600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * (23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 : Int) = (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 1 * 47586894176099501963286052454298281024603017095289473552826974630190246575114043619085937862605452164534383248107712529591963371727118464890163792985944856985600 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2)))) = N3.frac (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249) (23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G006082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G006082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G006082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G006082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595307853513 : Int) * 1099511627776 - (1190615707025 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190615707025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1190615707025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1190615707025 : Int) = (1 : Int) * 1099511627776 * (1190615707025 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) / q11EdgeS003G006082F03LogDown) = N3.frac (1) (1190615707025) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((92839512836187338254636467754114485367979046845733679103628195760602701814754728899871853355492579601632028933589963407251716105267853192 : Int) * 23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 - (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795) * (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) = (145842981162844994257261151691104931638581619158799340127449709166909073980981517176323905627822865161034978943953212789158776666042229210867625426195562587988387 : Int) * 1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 * 23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) = N3.frac (145842981162844994257261151691104931638581619158799340127449709166909073980981517176323905627822865161034978943953212789158776666042229210867625426195562587988387) (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G006082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((145842981162844994257261151691104931638581619158799340127449709166909073980981517176323905627822865161034978943953212789158776666042229210867625426195562587988387 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) * (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Int) = (24777991774151444941588846320768155590322137387927882039419894604001519655809665837392145430072972803176875002452103617107413690346736605638161036826371594186324469825147854379 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogK : Rat) * L2.lo)) = N3.frac (24777991774151444941588846320768155590322137387927882039419894604001519655809665837392145430072972803176875002452103617107413690346736605638161036826371594186324469825147854379) (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((92839512836187338254636467754114485367979046845733679103628195760602701814754728899871853355492579601632028933589963407251716105267853192 : Int) * 23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 + (29784595214543931181074015171876490957870478295367666332036097512006078780122150389717993004524206428558932223932627768962864480770418531655249 : Int) * 1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795) * (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) = (145842981162844998844088814730870333523979955627778947639503366653529689114540534025260037766634025177605901640681002787234339151666905631148755464840016462896733 : Int) * 1166260079454129453000161590411929499814345597591513996863211252528409648179961702309880147508101787021313382166312319727590860451278292795 * 23793447088049750981643026227149140512301508547644736776413487315095123287557021809542968931302726082267191624053856264795981685863559232445081896492972428492800 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) = N3.frac (145842981162844998844088814730870333523979955627778947639503366653529689114540534025260037766634025177605901640681002787234339151666905631148755464840016462896733) (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190615707025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((145842981162844998844088814730870333523979955627778947639503366653529689114540534025260037766634025177605901640681002787234339151666905631148755464840016462896733 : Int) * 1190615707025 + (1 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) * (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) = (145842981164383778666133747092942212112457779946230737180868244677308117709274219810805909567144516689790821623875841283911651985044768811797226014021222202105437 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 * 1190615707025 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) / q11EdgeS003G006082F03LogDown)) = N3.frac (145842981164383778666133747092942212112457779946230737180868244677308117709274219810805909567144516689790821623875841283911651985044768811797226014021222202105437) (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G006082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((145842981164383778666133747092942212112457779946230737180868244677308117709274219810805909567144516689790821623875841283911651985044768811797226014021222202105437 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600) * (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Int) = (24777991774157314938300703439491973166165218770240213491410611981859652084502338167297821800331422757878984857030023302610136407991478710217613755701810779972031587020848669141 : Int) * 1832095425779830825586513019490483819447216158168644731783838523262324493141890679334808607710309908334573755052146932389290589811494060898271306029958876993945600 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) / q11EdgeS003G006082F03LogDown)) + ((q11EdgeS003G006082F03LogK : Rat) * L2.hi)) = N3.frac (24777991774157314938300703439491973166165218770240213491410611981859652084502338167297821800331422757878984857030023302610136407991478710217613755701810779972031587020848669141) (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898142961798 : Int) * 6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 ≤ (24777991774151444941588846320768155590322137387927882039419894604001519655809665837392145430072972803176875002452103617107413690346736605638161036826371594186324469825147854379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6610042680479516486821762393208537245897978608341083676261721162344447980255029553471711500717943776888220516866760530066098993516393574672780885695311140748511468128099631104 rfl
  have hInt114 : (24777991774151444941588846320768155590322137387927882039419894604001519655809665837392145430072972803176875002452103617107413690346736605638161036826371594186324469825147854379 : Int) * 1099511627776 < ((3898142961798 : Int)+1) * 6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 378846730606874296818195109120273710855623069243162889686149180910879218314804886129456588997288722557022384180552902205059567471056303631781896706570561651488531871900368895 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogK : Rat) * L2.lo))) = N3.frac (3898142961798) 1099511627776 := root129_rdn_cert (3898142961798 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898142961800 : Int)-1) * 6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 < (24777991774157314938300703439491973166165218770240213491410611981859652084502338167297821800331422757878984857030023302610136407991478710217613755701810779972031587020848669141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6075282909086913951139755486984472503016106546712096881079497890341521879669905518998126924152982665982096450712091255339768726407026550331277453432343381381914656184169660415 rfl
  have hInt118 : (24777991774157314938300703439491973166165218770240213491410611981859652084502338167297821800331422757878984857030023302610136407991478710217613755701810779972031587020848669141 : Int) * 1099511627776 ≤ (3898142961800 : Int) * 6988889411086390783639957502328810956753601677584246565947870343255327198569834439601168089715232499445242901047313432271158560987449878304562782401881702400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 913606501999476832500202015344338453737495130872149684868372452913805318899928920603041165562249833463146450335222176931389834580423327973285328969538321018085343815830339584 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) / q11EdgeS003G006082F03LogDown)) + ((q11EdgeS003G006082F03LogK : Rat) * L2.hi))) = N3.frac (3898142961800) 1099511627776 := root129_rup_cert (3898142961800 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G006082F03LogPositive.lo = N3.frac (1949071480899) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G006082F03LogPositive.hi = N3.frac (487267870225) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898142961798 : Int) * 549755813888 = (1949071480899 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogK : Rat) * L2.lo))) = q11EdgeS003G006082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898142961800 : Int) * 137438953472 = (487267870225 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G006082F03LogY * q11EdgeS003G006082F03LogP6) / ((1 : Rat) - (q11EdgeS003G006082F03LogY ^ 2))))) + ((q11EdgeS003G006082F03LogUp - q11EdgeS003G006082F03LogDown) / q11EdgeS003G006082F03LogDown)) + ((q11EdgeS003G006082F03LogK : Rat) * L2.hi))) = q11EdgeS003G006082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G006082F03LogValue : QI := ⟨((1949071480899 : Rat) / 549755813888), ((487267870225 : Rat) / 137438953472)⟩
theorem q11EdgeS003G006082F03LogValue_exact : logI q11EdgeS003G006082F03LogArgument = q11EdgeS003G006082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G006082F03LogArgument q11EdgeS003G006082F03LogK q11EdgeS003G006082F03LogPositive q11EdgeS003G006082F03LogValue q11EdgeS003G006082F03LogK_exact q11EdgeS003G006082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03LogArgument = N3.frac (882777540588041354355822831474188506175576041) (25475898858682115980209165386272176025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25475898858682115980209165386272176025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25475898858682115980209165386272176024999999 rfl
  have hInt7 : (0 : Int) * 25475898858682115980209165386272176025000000 < (882777540588041354355822831474188506175576041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 882777540588041354355822831474188506175576040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G006082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F03LogPositive.lo = N3.frac (1949071480899) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G006082F03LogPositive.hi = N3.frac (487267870225) (137438953472) := rfl
  have hBridge11 : q11EdgeS003G006082F03LogValue.lo = N3.frac (1949071480899) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G006082F03LogValue.hi = N3.frac (487267870225) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949071480899 : Int) * 549755813888 = (1949071480899 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G006082F03LogPositive.lo = q11EdgeS003G006082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (487267870225 : Int) * 137438953472 = (487267870225 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS003G006082F03LogPositive.hi = q11EdgeS003G006082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G006082F03AtanMagnitude : Rat := ((29690665074046308624429 : Rat) / 1114427229050000000000)
def q11EdgeS003G006082F03AtanReduced : Rat := ((1114427229050000000000 : Rat) / 29690665074046308624429)
def q11EdgeS003G006082F03AtanRatio : Rat := ((1114427229050000000000 : Rat) / 29690665074046308624429)
def q11EdgeS003G006082F03AtanDown : Rat := ((20634864419 : Rat) / 549755813888)
def q11EdgeS003G006082F03AtanUp : Rat := ((41269728839 : Rat) / 1099511627776)
def q11EdgeS003G006082F03AtanIndex : Nat := 0
theorem q11EdgeS003G006082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G006082F03AtanArgument = q11EdgeS003G006082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G006082F03AtanArgument = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (0 : Int) * 1114427229050000000000 ≤ (29690665074046308624429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29690665074046308624429 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G006082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G006082F03AtanMagnitude = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29690665074046308624429 : Int) * 1114427229050000000000 = (29690665074046308624429 : Int) * 1114427229050000000000 := rfl
  have hBridge11 : q11EdgeS003G006082F03AtanArgument = q11EdgeS003G006082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G006082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G006082F03AtanMagnitude = q11EdgeS003G006082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G006082F03AtanMagnitude = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt5 : (1 : Int) * 1114427229050000000000 < (29690665074046308624429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28576237844996308624428 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1114427229050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1114427229050000000000 * (29690665074046308624429 : Int) = (1114427229050000000000 : Int) * 1 * (29690665074046308624429 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G006082F03AtanMagnitude) = N3.frac (1114427229050000000000) (29690665074046308624429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G006082F03AtanReduced = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hInt14 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1114427229050000000000 : Int) * 29690665074046308624429 = (1114427229050000000000 : Int) * 29690665074046308624429 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G006082F03AtanMagnitude) = q11EdgeS003G006082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G006082F03AtanIndex_exact : atIdx q11EdgeS003G006082F03AtanReduced = q11EdgeS003G006082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G006082F03AtanReduced = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29690665074046308624429 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29690665074046308624428 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1114427229050000000000 : Int) * 8 < (1 : Int) * 29690665074046308624429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20775247241646308624428 rfl
  have hBridge13 : q11EdgeS003G006082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G006082F03AtanIndex]
theorem q11EdgeS003G006082F03AtanRatio_exact : (q11EdgeS003G006082F03AtanReduced - (q11EdgeS003G006082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G006082F03AtanReduced * ((q11EdgeS003G006082F03AtanIndex : Rat) / 4)) = q11EdgeS003G006082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G006082F03AtanReduced = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G006082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G006082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G006082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1114427229050000000000 : Int) * 1 - (0 : Int) * 29690665074046308624429) * (29690665074046308624429 : Int) = (1114427229050000000000 : Int) * 29690665074046308624429 * 1 := rfl
  have hBridge16 : (q11EdgeS003G006082F03AtanReduced - ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1114427229050000000000) (29690665074046308624429) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1114427229050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29690665074046308624429 * 1 := rfl
  have hBridge22 : (q11EdgeS003G006082F03AtanReduced * ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G006082F03AtanReduced * ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1114427229050000000000 : Int) * 1 * (29690665074046308624429 : Int) = (1114427229050000000000 : Int) * 29690665074046308624429 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F03AtanReduced - ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F03AtanReduced * ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1114427229050000000000) (29690665074046308624429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G006082F03AtanRatio = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hInt35 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29690665074046308624429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1114427229050000000000 : Int) * 29690665074046308624429 = (1114427229050000000000 : Int) * 29690665074046308624429 := rfl
  have hBridge38 : ((q11EdgeS003G006082F03AtanReduced - ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G006082F03AtanReduced * ((q11EdgeS003G006082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G006082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G006082F03AtanDown_exact : rdn q11EdgeS003G006082F03AtanRatio = q11EdgeS003G006082F03AtanDown := by
  have hBridge1 : q11EdgeS003G006082F03AtanRatio = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hInt2 : 0 < (29690665074046308624429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41269728838 : Int) * 29690665074046308624429 ≤ (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24894345707754387416498 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 < ((41269728838 : Int)+1) * 29690665074046308624429 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4796319366291921207930 rfl
  have hBridge5 : (rdn q11EdgeS003G006082F03AtanRatio) = N3.frac (41269728838) 1099511627776 := root129_rdn_cert (41269728838 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41269728838 : Int) * 549755813888 = (20634864419 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G006082F03AtanRatio) = q11EdgeS003G006082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G006082F03AtanUp_exact : rup q11EdgeS003G006082F03AtanRatio = q11EdgeS003G006082F03AtanUp := by
  have hBridge1 : q11EdgeS003G006082F03AtanRatio = N3.frac (1114427229050000000000) (29690665074046308624429) := rfl
  have hInt2 : 0 < (29690665074046308624429 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41269728839 : Int)-1) * 29690665074046308624429 < (1114427229050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24894345707754387416497 rfl
  have hInt4 : (1114427229050000000000 : Int) * 1099511627776 ≤ (41269728839 : Int) * 29690665074046308624429 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4796319366291921207931 rfl
  have hBridge5 : (rup q11EdgeS003G006082F03AtanRatio) = N3.frac (41269728839) 1099511627776 := root129_rup_cert (41269728839 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G006082F03AtanUp = N3.frac (41269728839) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41269728839 : Int) * 1099511627776 = (41269728839 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G006082F03AtanRatio) = q11EdgeS003G006082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G006082F03AtanH0 : Rat := ((8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G006082F03AtanH1 : Rat := ((9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G006082F03AtanH2 : Rat := ((19112409417392352627677682995469500112169490208243161405290877600945350717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G006082F03AtanH3 : Rat := ((9033143716457511277196308957196291489734416951919 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G006082F03AtanH4 : Rat := ((3320713825273915620573935 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G006082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G006082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G006082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G006082F03AtanP1 : Rat := ((425797629590512207561 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G006082F03AtanP2 : Rat := ((181303621364899037098764013016565545568721 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G006082F03AtanP3 : Rat := ((77198652213349755512026969888053121137248317538746778941299481 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G006082F03AtanP4 : Rat := ((32871003120026674583989807644394088280654038795430148959430923774735371959333575841 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G006082F03AtanP5 : Rat := ((13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G006082F03AtanP6 : Rat := ((5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G006082F03AtanH6_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 6 0 = q11EdgeS003G006082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G006082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G006082F03AtanH5_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 5 1 = q11EdgeS003G006082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-425797629590512207561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH6)) = q11EdgeS003G006082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 5 0 q11EdgeS003G006082F03AtanH6 q11EdgeS003G006082F03AtanH5 q11EdgeS003G006082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ce46694d4d78f198 : q11EdgeS003G006082F03AtanH4 = N3.frac (3320713825273915620573935) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanH4_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 4 2 = q11EdgeS003G006082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH4 = N3.frac (3320713825273915620573935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce46694d4d78f198
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-425797629590512207561 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-425797629590512207561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH5) = N3.frac (-425797629590512207561) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-425797629590512207561 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3320713825273915620573935 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH5)) = N3.frac (3320713825273915620573935) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3320713825273915620573935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3320713825273915620573935 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH5)) = q11EdgeS003G006082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 4 1 q11EdgeS003G006082F03AtanH5 q11EdgeS003G006082F03AtanH4 q11EdgeS003G006082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_03b4dc18d41d4eb7 : q11EdgeS003G006082F03AtanH3 = N3.frac (9033143716457511277196308957196291489734416951919) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanH3_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 3 3 = q11EdgeS003G006082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH3 = N3.frac (9033143716457511277196308957196291489734416951919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03b4dc18d41d4eb7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH4 = N3.frac (3320713825273915620573935) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ce46694d4d78f198
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-425797629590512207561 : Int) * (3320713825273915620573935 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-1413952075350075598427277890815670626666522535 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH4) = N3.frac (-1413952075350075598427277890815670626666522535) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-1413952075350075598427277890815670626666522535 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9033143716457511277196308957196291489734416951919 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH4)) = N3.frac (9033143716457511277196308957196291489734416951919) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9033143716457511277196308957196291489734416951919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9033143716457511277196308957196291489734416951919 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH4)) = q11EdgeS003G006082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 3 2 q11EdgeS003G006082F03AtanH4 q11EdgeS003G006082F03AtanH3 q11EdgeS003G006082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c2853473e7aea981 : q11EdgeS003G006082F03AtanH2 = N3.frac (19112409417392352627677682995469500112169490208243161405290877600945350717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanH2_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 2 4 = q11EdgeS003G006082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH2 = N3.frac (19112409417392352627677682995469500112169490208243161405290877600945350717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2853473e7aea981
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH3 = N3.frac (9033143716457511277196308957196291489734416951919) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03b4dc18d41d4eb7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-425797629590512207561 : Int) * (9033143716457511277196308957196291489734416951919 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-3846291182218038218292050952482888404996772522630025123927909485259559 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH3) = N3.frac (-3846291182218038218292050952482888404996772522630025123927909485259559) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-3846291182218038218292050952482888404996772522630025123927909485259559 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19112409417392352627677682995469500112169490208243161405290877600945350717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH3)) = N3.frac (19112409417392352627677682995469500112169490208243161405290877600945350717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19112409417392352627677682995469500112169490208243161405290877600945350717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19112409417392352627677682995469500112169490208243161405290877600945350717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH3)) = q11EdgeS003G006082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 2 3 q11EdgeS003G006082F03AtanH3 q11EdgeS003G006082F03AtanH2 q11EdgeS003G006082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_806478f5daa0a5df : q11EdgeS003G006082F03AtanH1 = N3.frac (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanH1_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 1 5 = q11EdgeS003G006082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH1 = N3.frac (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_806478f5daa0a5df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH2 = N3.frac (19112409417392352627677682995469500112169490208243161405290877600945350717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c2853473e7aea981
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-425797629590512207561 : Int) * (19112409417392352627677682995469500112169490208243161405290877600945350717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-8138018625689046188471081213933838584005248649690997165698806578731689651341336665415044171237 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH2) = N3.frac (-8138018625689046188471081213933838584005248649690997165698806578731689651341336665415044171237) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-8138018625689046188471081213933838584005248649690997165698806578731689651341336665415044171237 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH2)) = N3.frac (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH2)) = q11EdgeS003G006082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 1 4 q11EdgeS003G006082F03AtanH2 q11EdgeS003G006082F03AtanH1 q11EdgeS003G006082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa4e2c2a2a3712c6 : q11EdgeS003G006082F03AtanH0 = N3.frac (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanH0_exact : hsum (-q11EdgeS003G006082F03AtanDown ^ 2) 0 6 = q11EdgeS003G006082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge8 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (-425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G006082F03AtanH0 = N3.frac (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa4e2c2a2a3712c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G006082F03AtanH1 = N3.frac (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_806478f5daa0a5df
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-425797629590512207561 : Int) * (9628834741095604489617193257168225115971165545576613492243805322462923713773033019883495933999643 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-4099935008477281713205171301454609002629944922449351667587451188201640389927134647799552654010138067262743744115900723 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH1) = N3.frac (-4099935008477281713205171301454609002629944922449351667587451188201640389927134647799552654010138067262743744115900723) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-4099935008477281713205171301454609002629944922449351667587451188201640389927134647799552654010138067262743744115900723 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH1)) = N3.frac (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G006082F03AtanDown ^ 2)) * q11EdgeS003G006082F03AtanH1)) = q11EdgeS003G006082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G006082F03AtanDown ^ 2) 0 5 q11EdgeS003G006082F03AtanH1 q11EdgeS003G006082F03AtanH0 q11EdgeS003G006082F03AtanH1_exact hBridge33
theorem q11EdgeS003G006082F03AtanP0_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G006082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G006082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5b85730def51bb19 : q11EdgeS003G006082F03AtanP1 = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP1_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G006082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP1 = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b85730def51bb19
  have hBridge2 : q11EdgeS003G006082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP0 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (425797629590512207561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (425797629590512207561 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP0 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 0 q11EdgeS003G006082F03AtanP0 q11EdgeS003G006082F03AtanP1 q11EdgeS003G006082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_915b8ed477a765c1 : q11EdgeS003G006082F03AtanP2 = N3.frac (181303621364899037098764013016565545568721) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP2_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G006082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP2 = N3.frac (181303621364899037098764013016565545568721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_915b8ed477a765c1
  have hBridge2 : q11EdgeS003G006082F03AtanP1 = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5b85730def51bb19
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (425797629590512207561 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (181303621364899037098764013016565545568721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP1 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (181303621364899037098764013016565545568721) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (181303621364899037098764013016565545568721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (181303621364899037098764013016565545568721 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP1 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 1 q11EdgeS003G006082F03AtanP1 q11EdgeS003G006082F03AtanP2 q11EdgeS003G006082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_517f49baef1cfd95 : q11EdgeS003G006082F03AtanP3 = N3.frac (77198652213349755512026969888053121137248317538746778941299481) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP3_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G006082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP3 = N3.frac (77198652213349755512026969888053121137248317538746778941299481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_517f49baef1cfd95
  have hBridge2 : q11EdgeS003G006082F03AtanP2 = N3.frac (181303621364899037098764013016565545568721) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_915b8ed477a765c1
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (181303621364899037098764013016565545568721 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (77198652213349755512026969888053121137248317538746778941299481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP2 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (77198652213349755512026969888053121137248317538746778941299481) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77198652213349755512026969888053121137248317538746778941299481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (77198652213349755512026969888053121137248317538746778941299481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP2 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 2 q11EdgeS003G006082F03AtanP2 q11EdgeS003G006082F03AtanP3 q11EdgeS003G006082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5f67cd26be13eb74 : q11EdgeS003G006082F03AtanP4 = N3.frac (32871003120026674583989807644394088280654038795430148959430923774735371959333575841) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP4_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G006082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP4 = N3.frac (32871003120026674583989807644394088280654038795430148959430923774735371959333575841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f67cd26be13eb74
  have hBridge2 : q11EdgeS003G006082F03AtanP3 = N3.frac (77198652213349755512026969888053121137248317538746778941299481) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_517f49baef1cfd95
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77198652213349755512026969888053121137248317538746778941299481 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (32871003120026674583989807644394088280654038795430148959430923774735371959333575841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP3 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (32871003120026674583989807644394088280654038795430148959430923774735371959333575841) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32871003120026674583989807644394088280654038795430148959430923774735371959333575841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (32871003120026674583989807644394088280654038795430148959430923774735371959333575841 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP3 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 3 q11EdgeS003G006082F03AtanP3 q11EdgeS003G006082F03AtanP4 q11EdgeS003G006082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f78a20ad92e5f91d : q11EdgeS003G006082F03AtanP5 = N3.frac (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP5_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G006082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP5 = N3.frac (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f78a20ad92e5f91d
  have hBridge2 : q11EdgeS003G006082F03AtanP4 = N3.frac (32871003120026674583989807644394088280654038795430148959430923774735371959333575841) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5f67cd26be13eb74
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32871003120026674583989807644394088280654038795430148959430923774735371959333575841 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP4 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP4 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 4 q11EdgeS003G006082F03AtanP4 q11EdgeS003G006082F03AtanP5 q11EdgeS003G006082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a81a2e7b9f53a95b : q11EdgeS003G006082F03AtanP6 = N3.frac (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanP6_exact : (q11EdgeS003G006082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G006082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G006082F03AtanP6 = N3.frac (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a81a2e7b9f53a95b
  have hBridge2 : q11EdgeS003G006082F03AtanP5 = N3.frac (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f78a20ad92e5f91d
  have hBridge3 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (20634864419 : Int) * (20634864419 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (425797629590512207561 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G006082F03AtanDown ^ 2) = (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanDown) := pow_two q11EdgeS003G006082F03AtanDown
  have hBridge10 : (q11EdgeS003G006082F03AtanDown ^ 2) = N3.frac (425797629590512207561) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13996395210769689071768891712946670550734082625235108840042499073170673311225824587488008777256927133801 : Int) * (425797629590512207561 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G006082F03AtanP5 * (q11EdgeS003G006082F03AtanDown ^ 2)) = N3.frac (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G006082F03AtanP5 * (q11EdgeS003G006082F03AtanDown ^ 2)) = q11EdgeS003G006082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G006082F03AtanDown ^ 2) 5 q11EdgeS003G006082F03AtanP5 q11EdgeS003G006082F03AtanP6 q11EdgeS003G006082F03AtanP5_exact hBridge19
def q11EdgeS003G006082F03AtanSeries : QI := ⟨((54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Rat) / (3465 * 2 ^ 507)), ((54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G006082F03AtanShifted : QI := ⟨((54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Rat) / (3465 * 2 ^ 507)), ((54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Rat) / (3465 * 2 ^ 507))⟩
def q11EdgeS003G006082F03AtanPositive : QI := ⟨((42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Rat) / (66089630126953125 * 2 ^ 507)), ((42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Rat) / (66089630126953125 * 2 ^ 507))⟩
def q11EdgeS003G006082F03AtanValue : QI := ⟨((1685858461873 : Rat) / 1099511627776), ((1685858461875 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1f372e951d2a6bbe : q11EdgeS003G006082F03AtanSeries.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c62a99582e6d362d : q11EdgeS003G006082F03AtanSeries.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanSeries_exact : atser q11EdgeS003G006082F03AtanRatio = q11EdgeS003G006082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G006082F03AtanRatio q11EdgeS003G006082F03AtanDown q11EdgeS003G006082F03AtanUp q11EdgeS003G006082F03AtanH0 q11EdgeS003G006082F03AtanP6 q11EdgeS003G006082F03AtanSeries
    q11EdgeS003G006082F03AtanDown_exact q11EdgeS003G006082F03AtanUp_exact q11EdgeS003G006082F03AtanH0_exact q11EdgeS003G006082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03AtanDown = N3.frac (20634864419) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G006082F03AtanUp = N3.frac (41269728839) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G006082F03AtanH0 = N3.frac (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fa4e2c2a2a3712c6
  have hBridge7 : q11EdgeS003G006082F03AtanP6 = N3.frac (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a81a2e7b9f53a95b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (20634864419 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20634864419 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G006082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (20634864419 : Int) * (8733688959103962428401794761306393188411853035695968101416626094137329619657294290539428132029268754438015079386323615437 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (180218487548827500435741029755821890760783709324139869077680921284941327468341104929663893878218392087541445702614309527400390436103 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) = N3.frac (180218487548827500435741029755821890760783709324139869077680921284941327468341104929663893878218392087541445702614309527400390436103) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (20634864419 : Int) * (5959631903557731105634221903046266132565193742494175691756794732366372369010845957659004483437284940072363929689148930869361 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (122976196317060665104021135975919864729674253554834514296566995224393484869406643476787772150241505827863769737961637003988068036166259 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) = N3.frac (122976196317060665104021135975919864729674253554834514296566995224393484869406643476787772150241505827863769737961637003988068036166259) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (122976196317060665104021135975919864729674253554834514296566995224393484869406643476787772150241505827863769737961637003988068036166259 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9459707409004666546463164305839989594590327196525731868966691940337960374569741805906751703864731217527982287535510538768312925858943 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat)) = N3.frac (9459707409004666546463164305839989594590327196525731868966691940337960374569741805906751703864731217527982287535510538768312925858943) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((180218487548827500435741029755821890760783709324139869077680921284941327468341104929663893878218392087541445702614309527400390436103 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (9459707409004666546463164305839989594590327196525731868966691940337960374569741805906751703864731217527982287535510538768312925858943 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) - ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat))) = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((180218487548827500435741029755821890760783709324139869077680921284941327468341104929663893878218392087541445702614309527400390436103 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (9459707409004666546463164305839989594590327196525731868966691940337960374569741805906751703864731217527982287535510538768312925858943 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (54467695692418782213510931970712496446132130998437996465187375009071458262803181537796930608110193162991274350440173743811301280005889374131700484483105527 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) + ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat))) = N3.frac (54467695692418782213510931970712496446132130998437996465187375009071458262803181537796930608110193162991274350440173743811301280005889374131700484483105527) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41269728839 : Int) * 549755813888 - (20634864419 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G006082F03AtanUp - q11EdgeS003G006082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((54467695692418782213510931970712496446132130998437996465187375009071458262803181537796930608110193162991274350440173743811301280005889374131700484483105527 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 507 : Nat) : Int)) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) + ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F03AtanUp - q11EdgeS003G006082F03AtanDown)) = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G006082F03AtanSeries.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f372e951d2a6bbe
  have hBridge52 : q11EdgeS003G006082F03AtanSeries.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c62a99582e6d362d
  have hInt53 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) - ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat))) = q11EdgeS003G006082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanH0) + ((q11EdgeS003G006082F03AtanDown * q11EdgeS003G006082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G006082F03AtanUp - q11EdgeS003G006082F03AtanDown)) = q11EdgeS003G006082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7c66e120521a22d6 : q11EdgeS003G006082F03AtanShifted.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1768c1a4a0525cad : q11EdgeS003G006082F03AtanShifted.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanShifted_exact : atanS q11EdgeS003G006082F03AtanReduced = q11EdgeS003G006082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G006082F03AtanReduced q11EdgeS003G006082F03AtanRatio q11EdgeS003G006082F03AtanIndex q11EdgeS003G006082F03AtanSeries q11EdgeS003G006082F03AtanShifted
    q11EdgeS003G006082F03AtanIndex_exact q11EdgeS003G006082F03AtanRatio_exact q11EdgeS003G006082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03AtanSeries.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1f372e951d2a6bbe
  have hBridge5 : q11EdgeS003G006082F03AtanSeries.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c62a99582e6d362d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G006082F03AtanSeries.lo) = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) + (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * 1) * (((3465 * 2 ^ 507 : Nat) : Int) : Int) = (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * 1 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G006082F03AtanSeries.hi) = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G006082F03AtanShifted.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c66e120521a22d6
  have hBridge17 : q11EdgeS003G006082F03AtanShifted.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1768c1a4a0525cad
  have hInt18 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G006082F03AtanSeries.lo) = q11EdgeS003G006082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) = (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G006082F03AtanSeries.hi) = q11EdgeS003G006082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G006082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f2dae753664ad129 : q11EdgeS003G006082F03AtanPositive.lo = N3.frac (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3a399803532a5d5c : q11EdgeS003G006082F03AtanPositive.hi = N3.frac (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G006082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G006082F03AtanPositive_exact : atanP q11EdgeS003G006082F03AtanMagnitude = q11EdgeS003G006082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G006082F03AtanMagnitude q11EdgeS003G006082F03AtanReduced q11EdgeS003G006082F03AtanShifted q11EdgeS003G006082F03AtanPositive
    q11EdgeS003G006082F03AtanReduced_exact q11EdgeS003G006082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03AtanMagnitude = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (1 : Int) * 1114427229050000000000 < (29690665074046308624429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28576237844996308624428 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G006082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G006082F03AtanShifted.lo = N3.frac (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7c66e120521a22d6
  have hBridge24 : q11EdgeS003G006082F03AtanShifted.hi = N3.frac (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047) (((3465 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1768c1a4a0525cad
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (54467695693739199538565242649635498692376432908767451123919568006840864862547067411211296803632270878703554584823572219926495853776974241774368197933581047 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Int) * 100000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F03AtanShifted.hi) = N3.frac (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 507 : Nat) : Int) - (54467695692418782147955159626310157279142402358966868574676407537148136410864006391254865212341882448057485042657586406342384027384801340467291908280630537 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) = (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Int) * 200000000000000000000 * ((3465 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F03AtanShifted.lo) = N3.frac (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G006082F03AtanPositive.lo = N3.frac (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2dae753664ad129
  have hBridge46 : q11EdgeS003G006082F03AtanPositive.hi = N3.frac (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a399803532a5d5c
  have hInt47 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G006082F03AtanShifted.hi) = q11EdgeS003G006082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) = (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G006082F03AtanShifted.lo) = q11EdgeS003G006082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G006082F03AtanValue_exact : atanI q11EdgeS003G006082F03AtanArgument = q11EdgeS003G006082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G006082F03AtanArgument q11EdgeS003G006082F03AtanMagnitude q11EdgeS003G006082F03AtanPositive q11EdgeS003G006082F03AtanValue
    q11EdgeS003G006082F03AtanMagnitude_exact q11EdgeS003G006082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03AtanArgument = N3.frac (29690665074046308624429) (1114427229050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1114427229050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1114427229049999999999 rfl
  have hInt7 : (0 : Int) * 1114427229050000000000 ≤ (29690665074046308624429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29690665074046308624429 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G006082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G006082F03AtanPositive.lo = N3.frac (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f2dae753664ad129
  have hBridge10 : q11EdgeS003G006082F03AtanPositive.hi = N3.frac (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219) (((66089630126953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a399803532a5d5c
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1685858461873 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) ≤ (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9759823927035539830429579886469562581267337772276023533797014431880040009596698601048641494006212219553551925973397655143991472659782673040430213221697364784712559624192 rfl
  have hInt13 : (42458280957164509811935500642662706436551578777047508136287699470596340933789922624724855796533197679490016244264082574090295864529765814235432025556550502619612322964517 : Int) * 1099511627776 < ((1685858461873 : Int)+1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17931334413687437658817740180687739817245027192419336562784051462780857462430150355666521762608186961422576883845927652587790250805776132940486163968702635215287440375807 rfl
  have hBridge14 : (rdn q11EdgeS003G006082F03AtanPositive.lo) = N3.frac (1685858461873) 1099511627776 := root129_rdn_cert (1685858461873 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1685858461875 : Int)-1) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) < (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9759825454073483577566524813216628658937861736851585306564337874991112049705159524738105630324355954810654136626068198249671100244817622923874808694139016168480067026943 rfl
  have hInt17 : (42458280957189694775121176340664488388916982525015904636478411176204667443815733018207949399632970985832240542720425478609985770404274674151682568726890200603069150944219 : Int) * 1099511627776 ≤ (1685858461875 : Int) * ((66089630126953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17931332886649493911680795253940673739574503227843774790016728019669785422321689431977057626290043226165474673193257109482110623220741183057041568496260983831519932973056 rfl
  have hBridge18 : (rup q11EdgeS003G006082F03AtanPositive.hi) = N3.frac (1685858461875) 1099511627776 := root129_rup_cert (1685858461875 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G006082F03AtanValue.lo = N3.frac (1685858461873) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G006082F03AtanValue.hi = N3.frac (1685858461875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685858461873 : Int) * 1099511627776 = (1685858461873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G006082F03AtanPositive.lo) = q11EdgeS003G006082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685858461875 : Int) * 1099511627776 = (1685858461875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G006082F03AtanPositive.hi) = q11EdgeS003G006082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G006082F03 : EV := ⟨⟨((2684842561715 : Rat) / 549755813888), ((2684842561719 : Rat) / 549755813888)⟩, ⟨((1949071480899 : Rat) / 1099511627776), ((487267870225 : Rat) / 274877906944)⟩, ⟨((1685858461873 : Rat) / 1099511627776), ((1685858461875 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G006082F03AtU_exact : edge q11EdgeS003G006082F03U q11EdgeS003G006082Y = q11EdgeS003G006082F03 := by
  refine q11Edge082_exact q11EdgeS003G006082F03U q11EdgeS003G006082Y q11EdgeS003G006082F03LogArgument q11EdgeS003G006082F03AtanArgument q11EdgeS003G006082F03LogValue q11EdgeS003G006082F03AtanValue q11EdgeS003G006082F03
    q11EdgeS003G006082F03LogArgument_exact q11EdgeS003G006082F03AtanArgument_exact q11EdgeS003G006082F03LogValue_exact q11EdgeS003G006082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G006082F03U = N3.frac (29690665074046308624429) (5047365536463761605000) := rfl
  have hBridge5 : q11EdgeS003G006082Y = N3.frac (222885445810000000) (1009473107292752321) := rfl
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
  have hInt17 : 0 < (5047365536463761605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5047365536463761604999 rfl
  have hInt18 : (0 : Int) * 5047365536463761605000 ≤ (29690665074046308624429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29690665074046308624429 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G006082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009473107292752321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009473107292752320 rfl
  have hInt22 : (0 : Int) * 1009473107292752321 ≤ (222885445810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222885445810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G006082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G006082F03LogValue.lo = N3.frac (1949071480899) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G006082F03LogValue.hi = N3.frac (487267870225) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949071480899 : Int) * (1099511627776 : Int) = (1949071480899 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) = N3.frac (1949071480899) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (487267870225 : Int) * (274877906944 : Int) = (487267870225 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) = N3.frac (487267870225) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G006082F03AtanValue.lo = N3.frac (1685858461873) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G006082F03AtanValue.hi = N3.frac (1685858461875) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949071480899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849559853123 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) - (1 : Rat)) = N3.frac (849559853123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29690665074046308624429 : Int) * (849559853123 : Int) * (5549637096977754005149560340480000 : Int) = (25223997059430967874270229409741767 : Int) * 5047365536463761605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) - (1 : Rat))) = N3.frac (25223997059430967874270229409741767) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (222885445810000000 : Int) * (1685858461873 : Int) * (8671307964027740633046188032 : Int) = (2935572772243160098454140625 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.lo) = N3.frac (2935572772243160098454140625) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5549637096977754005149560340480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((25223997059430967874270229409741767 : Int) * 8671307964027740633046188032 + (2935572772243160098454140625 : Int) * 5549637096977754005149560340480000) * (5549637096977754005149560340480000 : Int) = (27102763633666590337280879409741767 : Int) * 5549637096977754005149560340480000 * 8671307964027740633046188032 := rfl
  have hBridge57 : ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.lo)) = N3.frac (27102763633666590337280879409741767) (5549637096977754005149560340480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((487267870225 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (212389963281 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) - (1 : Rat)) = N3.frac (212389963281) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5047365536463761605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29690665074046308624429 : Int) * (212389963281 : Int) * (1387409274244438501287390085120000 : Int) = (6305999264865164634836068929591549 : Int) * 5047365536463761605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) - (1 : Rat))) = N3.frac (6305999264865164634836068929591549) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009473107292752321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (222885445810000000 : Int) * (1685858461875 : Int) * (8671307964027740633046188032 : Int) = (2935572772246642683544921875 : Int) * 1009473107292752321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.hi) = N3.frac (2935572772246642683544921875) (8671307964027740633046188032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8671307964027740633046188032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1387409274244438501287390085120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6305999264865164634836068929591549 : Int) * 8671307964027740633046188032 + (2935572772246642683544921875 : Int) * 1387409274244438501287390085120000) * (1387409274244438501287390085120000 : Int) = (6775690908424627464203256429591549 : Int) * 1387409274244438501287390085120000 * 8671307964027740633046188032 := rfl
  have hBridge77 : ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.hi)) = N3.frac (6775690908424627464203256429591549) (1387409274244438501287390085120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5549637096977754005149560340480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5369685123430 : Int) * 5549637096977754005149560340480000 ≤ (27102763633666590337280879409741767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4231401905758805045350680538120192 rfl
  have hInt80 : (27102763633666590337280879409741767 : Int) * 1099511627776 < ((5369685123430 : Int)+1) * 5549637096977754005149560340480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1318235191218948959798879802359807 rfl
  have hBridge81 : (rdn ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.lo))) = N3.frac (5369685123430) 1099511627776 := root129_rdn_cert (5369685123430 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1387409274244438501287390085120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5369685123438 : Int)-1) * 1387409274244438501287390085120000 < (6775690908424627464203256429591549 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119956276383135190984838845825023 rfl
  have hInt84 : (6775690908424627464203256429591549 : Int) * 1099511627776 ≤ (5369685123438 : Int) * 1387409274244438501287390085120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267452997861303310302551239294976 rfl
  have hBridge85 : (rup ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.hi))) = N3.frac (5369685123438) 1099511627776 := root129_rup_cert (5369685123438 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G006082F03.g.lo = N3.frac (2684842561715) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5369685123430 : Int) * 549755813888 = (2684842561715 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.lo))) = q11EdgeS003G006082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G006082F03.g.hi = N3.frac (2684842561719) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5369685123438 : Int) * 549755813888 = (2684842561719 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G006082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G006082Y * q11EdgeS003G006082F03AtanValue.hi))) = q11EdgeS003G006082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G006082F03.l.lo = N3.frac (1949071480899) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949071480899 : Int) * 1099511627776 = (1949071480899 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.lo) = q11EdgeS003G006082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G006082F03.l.hi = N3.frac (487267870225) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (487267870225 : Int) * 274877906944 = (487267870225 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G006082F03LogValue.hi) = q11EdgeS003G006082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G006082F03.a.lo = N3.frac (1685858461873) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1685858461873 : Int) * 1099511627776 = (1685858461873 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G006082F03AtanValue.lo = q11EdgeS003G006082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G006082F03.a.hi = N3.frac (1685858461875) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1685858461875 : Int) * 1099511627776 = (1685858461875 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G006082F03AtanValue.hi = q11EdgeS003G006082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G006082F03_exact : edge (q11EdgeS003G006082X + frequencyEdge 3) q11EdgeS003G006082Y = q11EdgeS003G006082F03 := by
  rw [q11EdgeS003G006082F03U_exact]
  exact q11EdgeS003G006082F03AtU_exact

end Li2Lean.P0.Q11Data
end
