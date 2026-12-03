/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G001.Coordinates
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
def q11EdgeS004G001082F04U : Rat := ((36005527689379137985229 : Rat) / 5338757572619232605000)
def q11EdgeS004G001082F04LogArgument : Rat := ((1305280417123510395690775110623405505422182441 : Rat) / 28502332419199200701929519139095086025000000)
def q11EdgeS004G001082F04AtanArgument : Rat := ((36005527689379137985229 : Rat) / 2980334365950000000000)
theorem q11EdgeS004G001082F04U_exact : q11EdgeS004G001082X + frequencyEdge 4 = q11EdgeS004G001082F04U := by
  have hBridge1 : q11EdgeS004G001082X = N3.frac (11981118612592591262729) (5338757572619232605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11981118612592591262729 : Int) * 2 + (9 : Int) * 5338757572619232605000) * (5338757572619232605000 : Int) = (36005527689379137985229 : Int) * 5338757572619232605000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G001082X + frequencyEdge 4) = N3.frac (36005527689379137985229) (5338757572619232605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G001082F04U = N3.frac (36005527689379137985229) (5338757572619232605000) := rfl
  have hInt9 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36005527689379137985229 : Int) * 5338757572619232605000 = (36005527689379137985229 : Int) * 5338757572619232605000 := rfl
  have hBridge12 : (q11EdgeS004G001082X + frequencyEdge 4) = q11EdgeS004G001082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G001082F04LogArgument_exact : q11EdgeS004G001082F04U ^ 2 + q11EdgeS004G001082Y ^ 2 = q11EdgeS004G001082F04LogArgument := by
  have hBridge1 : q11EdgeS004G001082F04U = N3.frac (36005527689379137985229) (5338757572619232605000) := rfl
  have hInt2 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36005527689379137985229 : Int) * (36005527689379137985229 : Int) * (28502332419199200701929519139095086025000000 : Int) = (1296398024190647807171372610623405505422182441 : Int) * 5338757572619232605000 * 5338757572619232605000 := rfl
  have hBridge6 : (q11EdgeS004G001082F04U * q11EdgeS004G001082F04U) = N3.frac (1296398024190647807171372610623405505422182441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04U ^ 2) = (q11EdgeS004G001082F04U * q11EdgeS004G001082F04U) := pow_two q11EdgeS004G001082F04U
  have hBridge8 : (q11EdgeS004G001082F04U ^ 2) = N3.frac (1296398024190647807171372610623405505422182441) (28502332419199200701929519139095086025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt10 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (596066873190000000 : Int) * (596066873190000000 : Int) * (1140093296767968028077180765563803441 : Int) = (355295717314503540776100000000000000 : Int) * 1067751514523846521 * 1067751514523846521 := rfl
  have hBridge14 : (q11EdgeS004G001082Y * q11EdgeS004G001082Y) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G001082Y ^ 2) = (q11EdgeS004G001082Y * q11EdgeS004G001082Y) := pow_two q11EdgeS004G001082Y
  have hBridge16 : (q11EdgeS004G001082Y ^ 2) = N3.frac (355295717314503540776100000000000000) (1140093296767968028077180765563803441) := hBridge15.trans hBridge14
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1140093296767968028077180765563803441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1296398024190647807171372610623405505422182441 : Int) * 1140093296767968028077180765563803441 + (355295717314503540776100000000000000 : Int) * 28502332419199200701929519139095086025000000) * (28502332419199200701929519139095086025000000 : Int) = (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 * 1140093296767968028077180765563803441 := rfl
  have hBridge21 : ((q11EdgeS004G001082F04U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G001082F04LogArgument = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := rfl
  have hInt23 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 = (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 := rfl
  have hBridge26 : ((q11EdgeS004G001082F04U ^ 2) + (q11EdgeS004G001082Y ^ 2)) = q11EdgeS004G001082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G001082F04AtanArgument_exact : q11EdgeS004G001082F04U / q11EdgeS004G001082Y = q11EdgeS004G001082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G001082F04U = N3.frac (36005527689379137985229) (5338757572619232605000) := rfl
  have hBridge2 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
  have hInt3 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (596066873190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36005527689379137985229 : Int) * 1067751514523846521 * (2980334365950000000000 : Int) = (36005527689379137985229 : Int) * 5338757572619232605000 * (596066873190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G001082F04U / q11EdgeS004G001082Y) = N3.frac (36005527689379137985229) (2980334365950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G001082F04AtanArgument = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hInt10 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36005527689379137985229 : Int) * 2980334365950000000000 = (36005527689379137985229 : Int) * 2980334365950000000000 := rfl
  have hBridge13 : (q11EdgeS004G001082F04U / q11EdgeS004G001082Y) = q11EdgeS004G001082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G001082F04LogK : Int := 6
def q11EdgeS004G001082F04LogDown : Rat := ((98345227001 : Rat) / 137438953472)
def q11EdgeS004G001082F04LogUp : Rat := ((786761816009 : Rat) / 1099511627776)
def q11EdgeS004G001082F04LogY : Rat := ((-39093726471 : Rat) / 235784180473)
theorem q11EdgeS004G001082F04LogK_exact : logRed q11EdgeS004G001082F04LogArgument = q11EdgeS004G001082F04LogK := by
  have hBridge1 : q11EdgeS004G001082F04LogArgument = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := rfl
  have hInt2 : (28502332419199200701929519139095086025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3884532143372410650412139706082685422052839 : Int) * 1305280417123510395690775110623405505422182441 + (177894344289360503087006255479191325489413032 : Int) * 28502332419199200701929519139095086025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G001082F04LogArgument.num = (1305280417123510395690775110623405505422182441 : Int) ∧ q11EdgeS004G001082F04LogArgument.den = (28502332419199200701929519139095086025000000 : Nat) := N3.canonical hInt2 (-3884532143372410650412139706082685422052839) (177894344289360503087006255479191325489413032) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1305280417123510395690775110623405505422182441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1305280417123510395690775110623405505422182441 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1305280417123510395690775110623405505422182441 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 28502332419199200701929519139095086025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (28502332419199200701929519139095086025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 28502332419199200701929519139095086025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (912074637414374422461744612451042752800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1305280417123510395690775110623405505422182441 : Int) * 1 * (912074637414374422461744612451042752800000000 : Int) = (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G001082F04LogArgument / pow2z (5 : Int)) = N3.frac (1305280417123510395690775110623405505422182441) (912074637414374422461744612451042752800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (912074637414374422461744612451042752800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912074637414374422461744612451042752799999999 rfl
  have hInt41 : (4 : Int) * 912074637414374422461744612451042752800000000 < (1305280417123510395690775110623405505422182441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267542701713033497225346882066045505066547322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G001082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G001082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G001082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1305280417123510395690775110623405505422182441 : Int) - (Nat.log2 28502332419199200701929519139095086025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G001082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G001082F04LogDown_exact : rdn (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK) = q11EdgeS004G001082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogArgument = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1824149274828748844923489224902085505600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1305280417123510395690775110623405505422182441 : Int) * 1 * (1824149274828748844923489224902085505600000000 : Int) = (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK) = N3.frac (1305280417123510395690775110623405505422182441) (1824149274828748844923489224902085505600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1824149274828748844923489224902085505600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (786761816008 : Int) * 1824149274828748844923489224902085505600000000 ≤ (1305280417123510395690775110623405505422182441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1664454366685243428901929018912956157555081216 rfl
  have hInt18 : (1305280417123510395690775110623405505422182441 : Int) * 1099511627776 < ((786761816008 : Int)+1) * 1824149274828748844923489224902085505600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159694908143505416021560205989129348044918783 rfl
  have hBridge19 : (rdn (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK)) = N3.frac (786761816008) 1099511627776 := root129_rdn_cert (786761816008 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F04LogDown = N3.frac (98345227001) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786761816008 : Int) * 137438953472 = (98345227001 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK)) = q11EdgeS004G001082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F04LogUp_exact : rup (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK) = q11EdgeS004G001082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G001082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G001082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G001082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogArgument = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := rfl
  have hInt10 : (28502332419199200701929519139095086025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1824149274828748844923489224902085505600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1305280417123510395690775110623405505422182441 : Int) * 1 * (1824149274828748844923489224902085505600000000 : Int) = (1305280417123510395690775110623405505422182441 : Int) * 28502332419199200701929519139095086025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK) = N3.frac (1305280417123510395690775110623405505422182441) (1824149274828748844923489224902085505600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1824149274828748844923489224902085505600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((786761816009 : Int)-1) * 1824149274828748844923489224902085505600000000 < (1305280417123510395690775110623405505422182441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1664454366685243428901929018912956157555081215 rfl
  have hInt18 : (1305280417123510395690775110623405505422182441 : Int) * 1099511627776 ≤ (786761816009 : Int) * 1824149274828748844923489224902085505600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159694908143505416021560205989129348044918784 rfl
  have hBridge19 : (rup (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK)) = N3.frac (786761816009) 1099511627776 := root129_rup_cert (786761816009 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G001082F04LogUp = N3.frac (786761816009) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (786761816009 : Int) * 1099511627776 = (786761816009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G001082F04LogArgument / pow2z q11EdgeS004G001082F04LogK)) = q11EdgeS004G001082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G001082F04LogY_exact : logCoordinate q11EdgeS004G001082F04LogDown = q11EdgeS004G001082F04LogY := by
  have hBridge1 : q11EdgeS004G001082F04LogDown = N3.frac (98345227001) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((98345227001 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39093726471 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G001082F04LogDown - (1 : Rat)) = N3.frac (-39093726471) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((98345227001 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (235784180473 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G001082F04LogDown + (1 : Rat)) = N3.frac (235784180473) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39093726471 : Int) * 137438953472 * (235784180473 : Int) = (-39093726471 : Int) * 137438953472 * (235784180473 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G001082F04LogDown - (1 : Rat)) / (q11EdgeS004G001082F04LogDown + (1 : Rat))) = N3.frac (-39093726471) (235784180473) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G001082F04LogDown = ((q11EdgeS004G001082F04LogDown - (1 : Rat)) / (q11EdgeS004G001082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G001082F04LogDown = N3.frac (-39093726471) (235784180473) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt23 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39093726471 : Int) * 235784180473 = (-39093726471 : Int) * 235784180473 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G001082F04LogDown = q11EdgeS004G001082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G001082F04LogH0 : Rat := ((206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228 : Rat) / 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865)
def q11EdgeS004G001082F04LogH1 : Rat := ((3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729 : Rat) / 11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555)
def q11EdgeS004G001082F04LogH2 : Rat := ((13496052256265248170708157356167990415376851905685976384519034837023328 : Rat) / 66152873052067504016000305577318636831804834011003129476358664802453265)
def q11EdgeS004G001082F04LogH3 : Rat := ((34741119856561125705196494740641071320108818135 : Rat) / 237984887396751350216219507084662872100447718957)
def q11EdgeS004G001082F04LogH4 : Rat := ((625290852419070874565588 : Rat) / 5503823796371099215869171)
def q11EdgeS004G001082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F04LogP1 : Rat := ((1528319449389366113841 : Rat) / 55594179761324234503729)
def q11EdgeS004G001082F04LogP2 : Rat := ((2335760339381815210281102757825642571773281 : Rat) / 3090712823334433119691162429670946390914905441)
def q11EdgeS004G001082F04LogP3 : Rat := ((3569787955789534749005666758684003703378041970072220343088082321 : Rat) / 171825644291084426015585209291736719043648919509099037600931596889489)
def q11EdgeS004G001082F04LogP4 : Rat := ((5455776363029052571148872580627318309776553803714810570933784992395831467488865504961 : Rat) / 9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481)
def q11EdgeS004G001082F04LogP5 : Rat := ((8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201 : Rat) / 531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649)
def q11EdgeS004G001082F04LogP6 : Rat := ((12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041 : Rat) / 29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121)
theorem q11EdgeS004G001082F04LogH6_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 6 0 = q11EdgeS004G001082F04LogH6 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G001082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G001082F04LogH5_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 5 1 = q11EdgeS004G001082F04LogH5 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55594179761324234503729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH6)) = q11EdgeS004G001082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 5 0 q11EdgeS004G001082F04LogH6 q11EdgeS004G001082F04LogH5 q11EdgeS004G001082F04LogH6_exact hBridge32
theorem q11EdgeS004G001082F04LogH4_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 4 2 = q11EdgeS004G001082F04LogH4 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH4 = N3.frac (625290852419070874565588) (5503823796371099215869171) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (611535977374566579541019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (1 : Int) * (611535977374566579541019 : Int) = (1528319449389366113841 : Int) * 55594179761324234503729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH5) = N3.frac (1528319449389366113841) (611535977374566579541019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (611535977374566579541019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5503823796371099215869171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 611535977374566579541019 + (1528319449389366113841 : Int) * 9) * (5503823796371099215869171 : Int) = (625290852419070874565588 : Int) * 9 * 611535977374566579541019 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH5)) = N3.frac (625290852419070874565588) (5503823796371099215869171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5503823796371099215869171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5503823796371099215869171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (625290852419070874565588 : Int) * 5503823796371099215869171 = (625290852419070874565588 : Int) * 5503823796371099215869171 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH5)) = q11EdgeS004G001082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 4 1 q11EdgeS004G001082F04LogH5 q11EdgeS004G001082F04LogH4 q11EdgeS004G001082F04LogH5_exact hBridge32
theorem q11EdgeS004G001082F04LogH3_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 3 3 = q11EdgeS004G001082F04LogH3 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH3 = N3.frac (34741119856561125705196494740641071320108818135) (237984887396751350216219507084662872100447718957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH4 = N3.frac (625290852419070874565588) (5503823796371099215869171) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5503823796371099215869171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33997841056678764316602786726380410300063959851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (625290852419070874565588 : Int) * (33997841056678764316602786726380410300063959851 : Int) = (106182685697480198370529716322951574292122612 : Int) * 55594179761324234503729 * 5503823796371099215869171 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH4) = N3.frac (106182685697480198370529716322951574292122612) (33997841056678764316602786726380410300063959851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33997841056678764316602786726380410300063959851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (237984887396751350216219507084662872100447718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33997841056678764316602786726380410300063959851 + (106182685697480198370529716322951574292122612 : Int) * 7) * (237984887396751350216219507084662872100447718957 : Int) = (34741119856561125705196494740641071320108818135 : Int) * 7 * 33997841056678764316602786726380410300063959851 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH4)) = N3.frac (34741119856561125705196494740641071320108818135) (237984887396751350216219507084662872100447718957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (237984887396751350216219507084662872100447718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (237984887396751350216219507084662872100447718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34741119856561125705196494740641071320108818135 : Int) * 237984887396751350216219507084662872100447718957 = (34741119856561125705196494740641071320108818135 : Int) * 237984887396751350216219507084662872100447718957 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH4)) = q11EdgeS004G001082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 3 2 q11EdgeS004G001082F04LogH4 q11EdgeS004G001082F04LogH3 q11EdgeS004G001082F04LogH4_exact hBridge32
theorem q11EdgeS004G001082F04LogH2_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 2 4 = q11EdgeS004G001082F04LogH2 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH2 = N3.frac (13496052256265248170708157356167990415376851905685976384519034837023328) (66152873052067504016000305577318636831804834011003129476358664802453265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH3 = N3.frac (34741119856561125705196494740641071320108818135) (237984887396751350216219507084662872100447718957) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (237984887396751350216219507084662872100447718957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13230574610413500803200061115463727366360966802200625895271732960490653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (34741119856561125705196494740641071320108818135 : Int) * (13230574610413500803200061115463727366360966802200625895271732960490653 : Int) = (53095529170349473501619248140852609803177020697070097849460375306535 : Int) * 55594179761324234503729 * 237984887396751350216219507084662872100447718957 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH3) = N3.frac (53095529170349473501619248140852609803177020697070097849460375306535) (13230574610413500803200061115463727366360966802200625895271732960490653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13230574610413500803200061115463727366360966802200625895271732960490653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66152873052067504016000305577318636831804834011003129476358664802453265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13230574610413500803200061115463727366360966802200625895271732960490653 + (53095529170349473501619248140852609803177020697070097849460375306535 : Int) * 5) * (66152873052067504016000305577318636831804834011003129476358664802453265 : Int) = (13496052256265248170708157356167990415376851905685976384519034837023328 : Int) * 5 * 13230574610413500803200061115463727366360966802200625895271732960490653 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH3)) = N3.frac (13496052256265248170708157356167990415376851905685976384519034837023328) (66152873052067504016000305577318636831804834011003129476358664802453265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66152873052067504016000305577318636831804834011003129476358664802453265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66152873052067504016000305577318636831804834011003129476358664802453265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13496052256265248170708157356167990415376851905685976384519034837023328 : Int) * 66152873052067504016000305577318636831804834011003129476358664802453265 = (13496052256265248170708157356167990415376851905685976384519034837023328 : Int) * 66152873052067504016000305577318636831804834011003129476358664802453265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH3)) = q11EdgeS004G001082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 2 3 q11EdgeS004G001082F04LogH3 q11EdgeS004G001082F04LogH2 q11EdgeS004G001082F04LogH3_exact hBridge32
theorem q11EdgeS004G001082F04LogH1_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 1 5 = q11EdgeS004G001082F04LogH1 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH1 = N3.frac (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729) (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH2 = N3.frac (13496052256265248170708157356167990415376851905685976384519034837023328) (66152873052067504016000305577318636831804834011003129476358664802453265) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (66152873052067504016000305577318636831804834011003129476358664802453265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (13496052256265248170708157356167990415376851905685976384519034837023328 : Int) * (3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185 : Int) = (20626279153225416301322008515112029261795078771446411591040667128263173557490142011620682848 : Int) * 55594179761324234503729 * 66152873052067504016000305577318636831804834011003129476358664802453265 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH2) = N3.frac (20626279153225416301322008515112029261795078771446411591040667128263173557490142011620682848) (3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185 + (20626279153225416301322008515112029261795078771446411591040667128263173557490142011620682848 : Int) * 3) * (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 : Int) = (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729 : Int) * 3 * 3677714716184702574936395053238418753957207723128137653241182230948763451531602159198990725185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH2)) = N3.frac (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729) (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729 : Int) * 11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 = (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729 : Int) * 11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH2)) = q11EdgeS004G001082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 1 4 q11EdgeS004G001082F04LogH2 q11EdgeS004G001082F04LogH1 q11EdgeS004G001082F04LogH2_exact hBridge32
theorem q11EdgeS004G001082F04LogH0_exact : hsum (q11EdgeS004G001082F04LogY ^ 2) 0 6 = q11EdgeS004G001082F04LogH0 := by
  have hBridge1 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt2 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge6 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge8 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G001082F04LogH0 = N3.frac (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228) (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G001082F04LogH1 = N3.frac (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729) (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555) := rfl
  have hInt19 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1528319449389366113841 : Int) * (3739593553644378823840361078783754841742592959442476888014304232333552972204072585233852773729 : Int) * (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) = (1905097853615266665108778551146996502165127643045929004583353566782657550951478276226607414066206150007933142694363 : Int) * 55594179761324234503729 * 11033144148554107724809185159715256261871623169384412959723546692846290354594806477596972175555 := rfl
  have hBridge23 : ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH1) = N3.frac (1905097853615266665108778551146996502165127643045929004583353566782657550951478276226607414066206150007933142694363) (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 + (1905097853615266665108778551146996502165127643045929004583353566782657550951478276226607414066206150007933142694363 : Int) * 1) * (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) = (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228 : Int) * 1 * 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH1)) = N3.frac (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228) (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228 : Int) * 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 = (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228 : Int) * 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G001082F04LogY ^ 2) * q11EdgeS004G001082F04LogH1)) = q11EdgeS004G001082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 0 5 q11EdgeS004G001082F04LogH1 q11EdgeS004G001082F04LogH0 q11EdgeS004G001082F04LogH1_exact hBridge32
theorem q11EdgeS004G001082F04LogP0_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F04LogP0 := by
  have hBridge1 : q11EdgeS004G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G001082F04LogP1_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F04LogP1 := by
  have hBridge1 : q11EdgeS004G001082F04LogP1 = N3.frac (1528319449389366113841) (55594179761324234503729) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1528319449389366113841 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 1 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP0 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1528319449389366113841 : Int) * 55594179761324234503729 = (1528319449389366113841 : Int) * 55594179761324234503729 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP0 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 0 q11EdgeS004G001082F04LogP0 q11EdgeS004G001082F04LogP1 q11EdgeS004G001082F04LogP0_exact hBridge19
theorem q11EdgeS004G001082F04LogP2_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F04LogP2 := by
  have hBridge1 : q11EdgeS004G001082F04LogP2 = N3.frac (2335760339381815210281102757825642571773281) (3090712823334433119691162429670946390914905441) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP1 = N3.frac (1528319449389366113841) (55594179761324234503729) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3090712823334433119691162429670946390914905441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1528319449389366113841 : Int) * (1528319449389366113841 : Int) * (3090712823334433119691162429670946390914905441 : Int) = (2335760339381815210281102757825642571773281 : Int) * 55594179761324234503729 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP1 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (2335760339381815210281102757825642571773281) (3090712823334433119691162429670946390914905441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3090712823334433119691162429670946390914905441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3090712823334433119691162429670946390914905441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2335760339381815210281102757825642571773281 : Int) * 3090712823334433119691162429670946390914905441 = (2335760339381815210281102757825642571773281 : Int) * 3090712823334433119691162429670946390914905441 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP1 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 1 q11EdgeS004G001082F04LogP1 q11EdgeS004G001082F04LogP2 q11EdgeS004G001082F04LogP1_exact hBridge19
theorem q11EdgeS004G001082F04LogP3_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F04LogP3 := by
  have hBridge1 : q11EdgeS004G001082F04LogP3 = N3.frac (3569787955789534749005666758684003703378041970072220343088082321) (171825644291084426015585209291736719043648919509099037600931596889489) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP2 = N3.frac (2335760339381815210281102757825642571773281) (3090712823334433119691162429670946390914905441) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (3090712823334433119691162429670946390914905441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (171825644291084426015585209291736719043648919509099037600931596889489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2335760339381815210281102757825642571773281 : Int) * (1528319449389366113841 : Int) * (171825644291084426015585209291736719043648919509099037600931596889489 : Int) = (3569787955789534749005666758684003703378041970072220343088082321 : Int) * 3090712823334433119691162429670946390914905441 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP2 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (3569787955789534749005666758684003703378041970072220343088082321) (171825644291084426015585209291736719043648919509099037600931596889489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (171825644291084426015585209291736719043648919509099037600931596889489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (171825644291084426015585209291736719043648919509099037600931596889489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3569787955789534749005666758684003703378041970072220343088082321 : Int) * 171825644291084426015585209291736719043648919509099037600931596889489 = (3569787955789534749005666758684003703378041970072220343088082321 : Int) * 171825644291084426015585209291736719043648919509099037600931596889489 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP2 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 2 q11EdgeS004G001082F04LogP2 q11EdgeS004G001082F04LogP3 q11EdgeS004G001082F04LogP2_exact hBridge19
theorem q11EdgeS004G001082F04LogP4_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F04LogP4 := by
  have hBridge1 : q11EdgeS004G001082F04LogP4 = N3.frac (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961) (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP3 = N3.frac (3569787955789534749005666758684003703378041970072220343088082321) (171825644291084426015585209291736719043648919509099037600931596889489) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (171825644291084426015585209291736719043648919509099037600931596889489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3569787955789534749005666758684003703378041970072220343088082321 : Int) * (1528319449389366113841 : Int) * (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 : Int) = (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961 : Int) * 171825644291084426015585209291736719043648919509099037600931596889489 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP3 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961) (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961 : Int) * 9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 = (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961 : Int) * 9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP3 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 3 q11EdgeS004G001082F04LogP3 q11EdgeS004G001082F04LogP4 q11EdgeS004G001082F04LogP3_exact hBridge19
theorem q11EdgeS004G001082F04LogP5_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F04LogP5 := by
  have hBridge1 : q11EdgeS004G001082F04LogP5 = N3.frac (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201) (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP4 = N3.frac (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961) (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5455776363029052571148872580627318309776553803714810570933784992395831467488865504961 : Int) * (1528319449389366113841 : Int) * (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 : Int) = (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201 : Int) * 9552505756323902792042584553866022737551188891241915982444629171295489484497667945971404481 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP4 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201) (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201 : Int) * 531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 = (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201 : Int) * 531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP4 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 4 q11EdgeS004G001082F04LogP4 q11EdgeS004G001082F04LogP5 q11EdgeS004G001082F04LogP4_exact hBridge19
theorem q11EdgeS004G001082F04LogP6_exact : (q11EdgeS004G001082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F04LogP6 := by
  have hBridge1 : q11EdgeS004G001082F04LogP6 = N3.frac (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041) (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121) := rfl
  have hBridge2 : q11EdgeS004G001082F04LogP5 = N3.frac (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201) (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649) := rfl
  have hBridge3 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hInt4 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge8 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge10 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge9.trans hBridge8
  have hInt11 : (531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8338169127136080036988485266403876866932653894611274796518780196522820671311656976681221983093582676265201 : Int) * (1528319449389366113841 : Int) * (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 : Int) = (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041 : Int) * 531063722188155566325175342479828020474591390909634295408971394761036951465225004138644135887674778157722161809649 * 55594179761324234503729 := rfl
  have hBridge15 : (q11EdgeS004G001082F04LogP5 * (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041) (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041 : Int) * 29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 = (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041 : Int) * 29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 := rfl
  have hBridge19 : (q11EdgeS004G001082F04LogP5 * (q11EdgeS004G001082F04LogY ^ 2)) = q11EdgeS004G001082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04LogY ^ 2) 5 q11EdgeS004G001082F04LogP5 q11EdgeS004G001082F04LogP6 q11EdgeS004G001082F04LogP5_exact hBridge19
def q11EdgeS004G001082F04LogPositive : QI := ⟨((4204738350765 : Rat) / 1099511627776), ((4204738351091 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F04LogPositive_exact : logPos q11EdgeS004G001082F04LogArgument q11EdgeS004G001082F04LogK = q11EdgeS004G001082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G001082F04LogArgument q11EdgeS004G001082F04LogK q11EdgeS004G001082F04LogDown q11EdgeS004G001082F04LogUp q11EdgeS004G001082F04LogY q11EdgeS004G001082F04LogH0 q11EdgeS004G001082F04LogP6 q11EdgeS004G001082F04LogPositive
    q11EdgeS004G001082F04LogDown_exact q11EdgeS004G001082F04LogUp_exact q11EdgeS004G001082F04LogY_exact q11EdgeS004G001082F04LogH0_exact q11EdgeS004G001082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04LogDown = N3.frac (98345227001) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G001082F04LogUp = N3.frac (786761816009) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G001082F04LogY = N3.frac (-39093726471) (235784180473) := rfl
  have hBridge7 : q11EdgeS004G001082F04LogH0 = N3.frac (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228) (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865) := rfl
  have hBridge8 : q11EdgeS004G001082F04LogP6 = N3.frac (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041) (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (98345227001 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98345227000 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G001082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (235784180473 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 235784180472 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39093726471 : Int) * 1 < (0 : Int) * 235784180473 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39093726470 rfl
  have hBridge16 : q11EdgeS004G001082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G001082F04LogY) = N3.frac (39093726471) (235784180473) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39093726471) (235784180473))
  have hInt18 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39093726471 : Int) * (206364630896055159700301285405880784384882813143255132737037340549781883865063104869604599730820995740730965439409228 : Int) * (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) = (-8067562433539256046251800787947207599577536684411419897788535362366449726531865294926310343800156235751992396488018683265274388 : Int) * 235784180473 * 204459533042439893035192506854733787882717685500209203732453986982999226314111626593377992316754789590723032296714865 := rfl
  have hBridge22 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0) = N3.frac (-8067562433539256046251800787947207599577536684411419897788535362366449726531865294926310343800156235751992396488018683265274388) (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8067562433539256046251800787947207599577536684411419897788535362366449726531865294926310343800156235751992396488018683265274388 : Int) * (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) = (-16135124867078512092503601575894415199155073368822839795577070724732899453063730589852620687600312471503984792976037366530548776 : Int) * 1 * 48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) = N3.frac (-16135124867078512092503601575894415199155073368822839795577070724732899453063730589852620687600312471503984792976037366530548776) (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6961304413561377770602338107127954890996432984140902677811386963205221001065351809586090016344425402014858499111908473826968212599821702973681950233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39093726471 : Int) * (12743386049300025299732119963675537349779123053173853691012634906965334484798602643738813703021074152261785059877470701272747041 : Int) * (6961304413561377770602338107127954890996432984140902677811386963205221001065351809586090016344425402014858499111908473826968212599821702973681950233 : Int) = (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 235784180473 * 29524052036046274001726708315677590658037076969665077916422573850108788341795852986899509345966118173716678544522874784337305580078681121 := rfl
  have hBridge32 : ((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) = N3.frac (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311) (6961304413561377770602338107127954890996432984140902677811386963205221001065351809586090016344425402014858499111908473826968212599821702973681950233) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (235784180473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39093726471 : Int) * (-39093726471 : Int) * (55594179761324234503729 : Int) = (1528319449389366113841 : Int) * 235784180473 * 235784180473 := rfl
  have hBridge37 : (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) = N3.frac (1528319449389366113841) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G001082F04LogY ^ 2) = (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogY) := pow_two q11EdgeS004G001082F04LogY
  have hBridge39 : (q11EdgeS004G001082F04LogY ^ 2) = N3.frac (1528319449389366113841) (55594179761324234503729) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55594179761324234503729 - (1528319449389366113841 : Int) * 1) * (55594179761324234503729 : Int) = (54065860311934868389888 : Int) * 1 * 55594179761324234503729 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2)) = N3.frac (54065860311934868389888) (55594179761324234503729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6961304413561377770602338107127954890996432984140902677811386963205221001065351809586090016344425402014858499111908473826968212599821702973681950233 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55594179761324234503729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6769933716591992906187695240112982904925656965098480377885782284025315946749665069416203758690837691137033446502270713794964284051861085969843224576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (54065860311934868389888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 55594179761324234503729 * (6769933716591992906187695240112982904925656965098480377885782284025315946749665069416203758690837691137033446502270713794964284051861085969843224576 : Int) = (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 6961304413561377770602338107127954890996432984140902677811386963205221001065351809586090016344425402014858499111908473826968212599821702973681950233 * (54065860311934868389888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))) = N3.frac (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311) (6769933716591992906187695240112982904925656965098480377885782284025315946749665069416203758690837691137033446502270713794964284051861085969843224576) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6769933716591992906187695240112982904925656965098480377885782284025315946749665069416203758690837691137033446502270713794964284051861085969843224576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * (3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 : Int) = (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 1 * 6769933716591992906187695240112982904925656965098480377885782284025315946749665069416203758690837691137033446502270713794964284051861085969843224576 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2)))) = N3.frac (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311) (3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G001082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G001082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G001082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G001082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((786761816009 : Int) * 137438953472 - (98345227001 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (786761816008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (98345227001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (786761816008 : Int) = (1 : Int) * 1099511627776 * (98345227001 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) / q11EdgeS004G001082F04LogDown) = N3.frac (1) (786761816008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-16135124867078512092503601575894415199155073368822839795577070724732899453063730589852620687600312471503984792976037366530548776 : Int) * 3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 - (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145) * (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) = (-62311386254478361502352484603397222006141153308931317832196569042983006488012091548101208918700516537507695563687267023890466650541101924961300596897 : Int) * 48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 * 3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) = N3.frac (-62311386254478361502352484603397222006141153308931317832196569042983006488012091548101208918700516537507695563687267023890466650541101924961300596897) (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G001082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62311386254478361502352484603397222006141153308931317832196569042983006488012091548101208918700516537507695563687267023890466650541101924961300596897 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) * (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Int) = (67897900677112691194658882709399143291049587604392094391799694091583690024376207087149960470538954084576432149014543845864742568140598108826218454512184963547824943 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogK : Rat) * L2.lo)) = N3.frac (67897900677112691194658882709399143291049587604392094391799694091583690024376207087149960470538954084576432149014543845864742568140598108826218454512184963547824943) (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-16135124867078512092503601575894415199155073368822839795577070724732899453063730589852620687600312471503984792976037366530548776 : Int) * 3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 + (498186448525692510081107287432889912946209288907029024605421700057889319027740279277342643671932499257130431117044196370873324387628622311 : Int) * 48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145) * (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) = (-62311386199677852164526308494475420388523262884848296052423376336386619481644266455049778198192825733595120645402919601015605049745036242322152142687 : Int) * 48208323438303954507664645776533841036509607315690182172108556073967882360065866351360622727120118690546181253606425414181831145 * 3384966858295996453093847620056491452462828482549240188942891142012657973374832534708101879345418845568516723251135356897482142025930542984921612288 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) = N3.frac (-62311386199677852164526308494475420388523262884848296052423376336386619481644266455049778198192825733595120645402919601015605049745036242322152142687) (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (786761816008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62311386199677852164526308494475420388523262884848296052423376336386619481644266455049778198192825733595120645402919601015605049745036242322152142687 : Int) * 786761816008 + (1 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) * (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) = (-62311386199441219967312016199254973034299677317432214331954014416275204062559153070260225978324253482492063225929166237744830330648608563047673018207 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 * 786761816008 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) / q11EdgeS004G001082F04LogDown)) = N3.frac (-62311386199441219967312016199254973034299677317432214331954014416275204062559153070260225978324253482492063225929166237744830330648608563047673018207) (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G001082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62311386199441219967312016199254973034299677317432214331954014416275204062559153070260225978324253482492063225929166237744830330648608563047673018207 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840) * (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Int) = (67897900682361442027803786604527386527721268599009341561251911959048618812351908662877915341868257615409610283736499050369065272318966489343204985346245353942514897 : Int) * 186173177206279804920161619103107029885455566540208210391859012810696188535615789408945603363998036506268419778812444629361517811426179864170688675840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) / q11EdgeS004G001082F04LogDown)) + ((q11EdgeS004G001082F04LogK : Rat) * L2.hi)) = N3.frac (67897900682361442027803786604527386527721268599009341561251911959048618812351908662877915341868257615409610283736499050369065272318966489343204985346245353942514897) (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4204738350765 : Int) * 17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 ≤ (67897900677112691194658882709399143291049587604392094391799694091583690024376207087149960470538954084576432149014543845864742568140598108826218454512184963547824943 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1634882140383722777927790051609603026620686910968196844115551476077267303571714198633770214434562785340926203763471010762413139671362543753741296860227102224416768 rfl
  have hInt115 : (67897900677112691194658882709399143291049587604392094391799694091583690024376207087149960470538954084576432149014543845864742568140598108826218454512184963547824943 : Int) * 1099511627776 < ((4204738350765 : Int)+1) * 17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16119975610154130932262183694032775769523375754990990700884430672159597600413861420963245487240665000367350523799666485171264324949817023981042703139772897775583231 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogK : Rat) * L2.lo))) = N3.frac (4204738350765) 1099511627776 := root129_rdn_cert (4204738350765 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4204738351091 : Int)-1) * 17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 < (67897900682361442027803786604527386527721268599009341561251911959048618812351908662877915341868257615409610283736499050369065272318966489343204985346245353942514897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2368685557370721977723840141979281153612449842768814428876635558182588972511430552354825284757428845659381815646608531869171847788827965573896083211813531598979071 rfl
  have hInt119 : (67897900682361442027803786604527386527721268599009341561251911959048618812351908662877915341868257615409610283736499050369065272318966489343204985346245353942514897 : Int) * 1099511627776 ≤ (4204738351091 : Int) * 17754857750537853710189973745642378796144062665959187544999982148236864903985575619597015701675227785708276727563137495933677464621179567734784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15386172193167131732466133603663097642531612823190373116123346590054275931474145067242190416917798940048894911916528964064505616832351602160887916788186468401020928 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) / q11EdgeS004G001082F04LogDown)) + ((q11EdgeS004G001082F04LogK : Rat) * L2.hi))) = N3.frac (4204738351091) 1099511627776 := root129_rup_cert (4204738351091 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G001082F04LogPositive.lo = N3.frac (4204738350765) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G001082F04LogPositive.hi = N3.frac (4204738351091) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4204738350765 : Int) * 1099511627776 = (4204738350765 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogK : Rat) * L2.lo))) = q11EdgeS004G001082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4204738351091 : Int) * 1099511627776 = (4204738351091 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G001082F04LogY * q11EdgeS004G001082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G001082F04LogY) * q11EdgeS004G001082F04LogP6) / ((1 : Rat) - (q11EdgeS004G001082F04LogY ^ 2))))) + ((q11EdgeS004G001082F04LogUp - q11EdgeS004G001082F04LogDown) / q11EdgeS004G001082F04LogDown)) + ((q11EdgeS004G001082F04LogK : Rat) * L2.hi))) = q11EdgeS004G001082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G001082F04LogValue : QI := ⟨((4204738350765 : Rat) / 1099511627776), ((4204738351091 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G001082F04LogValue_exact : logI q11EdgeS004G001082F04LogArgument = q11EdgeS004G001082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G001082F04LogArgument q11EdgeS004G001082F04LogK q11EdgeS004G001082F04LogPositive q11EdgeS004G001082F04LogValue q11EdgeS004G001082F04LogK_exact q11EdgeS004G001082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04LogArgument = N3.frac (1305280417123510395690775110623405505422182441) (28502332419199200701929519139095086025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (28502332419199200701929519139095086025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28502332419199200701929519139095086024999999 rfl
  have hInt7 : (0 : Int) * 28502332419199200701929519139095086025000000 < (1305280417123510395690775110623405505422182441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305280417123510395690775110623405505422182440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G001082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F04LogPositive.lo = N3.frac (4204738350765) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G001082F04LogPositive.hi = N3.frac (4204738351091) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G001082F04LogValue.lo = N3.frac (4204738350765) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G001082F04LogValue.hi = N3.frac (4204738351091) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4204738350765 : Int) * 1099511627776 = (4204738350765 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G001082F04LogPositive.lo = q11EdgeS004G001082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4204738351091 : Int) * 1099511627776 = (4204738351091 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G001082F04LogPositive.hi = q11EdgeS004G001082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G001082F04AtanMagnitude : Rat := ((36005527689379137985229 : Rat) / 2980334365950000000000)
def q11EdgeS004G001082F04AtanReduced : Rat := ((2980334365950000000000 : Rat) / 36005527689379137985229)
def q11EdgeS004G001082F04AtanRatio : Rat := ((2980334365950000000000 : Rat) / 36005527689379137985229)
def q11EdgeS004G001082F04AtanDown : Rat := ((91011366873 : Rat) / 1099511627776)
def q11EdgeS004G001082F04AtanUp : Rat := ((45505683437 : Rat) / 549755813888)
def q11EdgeS004G001082F04AtanIndex : Nat := 0
theorem q11EdgeS004G001082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G001082F04AtanArgument = q11EdgeS004G001082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G001082F04AtanArgument = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (0 : Int) * 2980334365950000000000 ≤ (36005527689379137985229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36005527689379137985229 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G001082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G001082F04AtanMagnitude = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36005527689379137985229 : Int) * 2980334365950000000000 = (36005527689379137985229 : Int) * 2980334365950000000000 := rfl
  have hBridge11 : q11EdgeS004G001082F04AtanArgument = q11EdgeS004G001082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G001082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G001082F04AtanMagnitude = q11EdgeS004G001082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G001082F04AtanMagnitude = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt5 : (1 : Int) * 2980334365950000000000 < (36005527689379137985229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33025193323429137985228 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2980334365950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2980334365950000000000 * (36005527689379137985229 : Int) = (2980334365950000000000 : Int) * 1 * (36005527689379137985229 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G001082F04AtanMagnitude) = N3.frac (2980334365950000000000) (36005527689379137985229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G001082F04AtanReduced = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hInt14 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2980334365950000000000 : Int) * 36005527689379137985229 = (2980334365950000000000 : Int) * 36005527689379137985229 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G001082F04AtanMagnitude) = q11EdgeS004G001082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G001082F04AtanIndex_exact : atIdx q11EdgeS004G001082F04AtanReduced = q11EdgeS004G001082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G001082F04AtanReduced = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36005527689379137985229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36005527689379137985228 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2980334365950000000000 : Int) * 8 < (1 : Int) * 36005527689379137985229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12162852761779137985228 rfl
  have hBridge13 : q11EdgeS004G001082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G001082F04AtanIndex]
theorem q11EdgeS004G001082F04AtanRatio_exact : (q11EdgeS004G001082F04AtanReduced - (q11EdgeS004G001082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G001082F04AtanReduced * ((q11EdgeS004G001082F04AtanIndex : Rat) / 4)) = q11EdgeS004G001082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G001082F04AtanReduced = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G001082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G001082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G001082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2980334365950000000000 : Int) * 1 - (0 : Int) * 36005527689379137985229) * (36005527689379137985229 : Int) = (2980334365950000000000 : Int) * 36005527689379137985229 * 1 := rfl
  have hBridge16 : (q11EdgeS004G001082F04AtanReduced - ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (2980334365950000000000) (36005527689379137985229) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2980334365950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36005527689379137985229 * 1 := rfl
  have hBridge22 : (q11EdgeS004G001082F04AtanReduced * ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G001082F04AtanReduced * ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2980334365950000000000 : Int) * 1 * (36005527689379137985229 : Int) = (2980334365950000000000 : Int) * 36005527689379137985229 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F04AtanReduced - ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F04AtanReduced * ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2980334365950000000000) (36005527689379137985229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G001082F04AtanRatio = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hInt35 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36005527689379137985229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2980334365950000000000 : Int) * 36005527689379137985229 = (2980334365950000000000 : Int) * 36005527689379137985229 := rfl
  have hBridge38 : ((q11EdgeS004G001082F04AtanReduced - ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G001082F04AtanReduced * ((q11EdgeS004G001082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G001082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G001082F04AtanDown_exact : rdn q11EdgeS004G001082F04AtanRatio = q11EdgeS004G001082F04AtanDown := by
  have hBridge1 : q11EdgeS004G001082F04AtanRatio = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hInt2 : 0 < (36005527689379137985229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (91011366873 : Int) * 36005527689379137985229 ≤ (2980334365950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28392655861033426081083 rfl
  have hInt4 : (2980334365950000000000 : Int) * 1099511627776 < ((91011366873 : Int)+1) * 36005527689379137985229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7612871828345711904145 rfl
  have hBridge5 : (rdn q11EdgeS004G001082F04AtanRatio) = N3.frac (91011366873) 1099511627776 := root129_rdn_cert (91011366873 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91011366873 : Int) * 1099511627776 = (91011366873 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G001082F04AtanRatio) = q11EdgeS004G001082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G001082F04AtanUp_exact : rup q11EdgeS004G001082F04AtanRatio = q11EdgeS004G001082F04AtanUp := by
  have hBridge1 : q11EdgeS004G001082F04AtanRatio = N3.frac (2980334365950000000000) (36005527689379137985229) := rfl
  have hInt2 : 0 < (36005527689379137985229 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((91011366874 : Int)-1) * 36005527689379137985229 < (2980334365950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28392655861033426081082 rfl
  have hInt4 : (2980334365950000000000 : Int) * 1099511627776 ≤ (91011366874 : Int) * 36005527689379137985229 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7612871828345711904146 rfl
  have hBridge5 : (rup q11EdgeS004G001082F04AtanRatio) = N3.frac (91011366874) 1099511627776 := root129_rup_cert (91011366874 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G001082F04AtanUp = N3.frac (45505683437) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91011366874 : Int) * 549755813888 = (45505683437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G001082F04AtanRatio) = q11EdgeS004G001082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G001082F04AtanH0 : Rat := ((141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531 : Rat) / (55 * 2 ^ 400))
def q11EdgeS004G001082F04AtanH1 : Rat := ((116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143 : Rat) / (165 * 2 ^ 320))
def q11EdgeS004G001082F04AtanH2 : Rat := ((19340705386166388984040458820788504270591106430685576321177741329694697451 : Rat) / (55 * 2 ^ 240))
def q11EdgeS004G001082F04AtanH3 : Rat := ((15991326228459365516553792366644332737723688950311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G001082F04AtanH4 : Rat := ((13223636395660094705584775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G001082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G001082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G001082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G001082F04AtanP1 : Rat := ((8283068900091801798129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G001082F04AtanP2 : Rat := ((68609230403668011238101223746339717667900641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G001082F04AtanP3 : Rat := ((568294982615855400530470321414063076145397667621168369308311700689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G001082F04AtanP4 : Rat := ((4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G001082F04AtanP5 : Rat := ((38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G001082F04AtanP6 : Rat := ((322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G001082F04AtanH6_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 6 0 = q11EdgeS004G001082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G001082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G001082F04AtanH5_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 5 1 = q11EdgeS004G001082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8283068900091801798129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH6)) = q11EdgeS004G001082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 5 0 q11EdgeS004G001082F04AtanH6 q11EdgeS004G001082F04AtanH5 q11EdgeS004G001082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0ee842c63538cfae : q11EdgeS004G001082F04AtanH4 = N3.frac (13223636395660094705584775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanH4_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 4 2 = q11EdgeS004G001082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH4 = N3.frac (13223636395660094705584775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee842c63538cfae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8283068900091801798129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8283068900091801798129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH5) = N3.frac (-8283068900091801798129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8283068900091801798129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13223636395660094705584775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH5)) = N3.frac (13223636395660094705584775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13223636395660094705584775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13223636395660094705584775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH5)) = q11EdgeS004G001082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 4 1 q11EdgeS004G001082F04AtanH5 q11EdgeS004G001082F04AtanH4 q11EdgeS004G001082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_060599b4ec143479 : q11EdgeS004G001082F04AtanH3 = N3.frac (15991326228459365516553792366644332737723688950311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanH3_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 3 3 = q11EdgeS004G001082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH3 = N3.frac (15991326228459365516553792366644332737723688950311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_060599b4ec143479
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH4 = N3.frac (13223636395660094705584775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee842c63538cfae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8283068900091801798129 : Int) * (13223636395660094705584775 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-12170254597223797669534399033540068355938431775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH4) = N3.frac (-12170254597223797669534399033540068355938431775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-12170254597223797669534399033540068355938431775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15991326228459365516553792366644332737723688950311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH4)) = N3.frac (15991326228459365516553792366644332737723688950311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15991326228459365516553792366644332737723688950311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15991326228459365516553792366644332737723688950311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH4)) = q11EdgeS004G001082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 3 2 q11EdgeS004G001082F04AtanH4 q11EdgeS004G001082F04AtanH3 q11EdgeS004G001082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ebaa5b289b6a6034 : q11EdgeS004G001082F04AtanH2 = N3.frac (19340705386166388984040458820788504270591106430685576321177741329694697451) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanH2_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 2 4 = q11EdgeS004G001082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH2 = N3.frac (19340705386166388984040458820788504270591106430685576321177741329694697451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebaa5b289b6a6034
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH3 = N3.frac (15991326228459365516553792366644332737723688950311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_060599b4ec143479
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8283068900091801798129 : Int) * (15991326228459365516553792366644332737723688950311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-18922465279167728275162737476719880702243286989246443631985376904824017 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH3) = N3.frac (-18922465279167728275162737476719880702243286989246443631985376904824017) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-18922465279167728275162737476719880702243286989246443631985376904824017 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19340705386166388984040458820788504270591106430685576321177741329694697451 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH3)) = N3.frac (19340705386166388984040458820788504270591106430685576321177741329694697451) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19340705386166388984040458820788504270591106430685576321177741329694697451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19340705386166388984040458820788504270591106430685576321177741329694697451 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH3)) = q11EdgeS004G001082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 2 3 q11EdgeS004G001082F04AtanH3 q11EdgeS004G001082F04AtanH2 q11EdgeS004G001082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1612a77be07e9558 : q11EdgeS004G001082F04AtanH1 = N3.frac (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanH1_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 1 5 = q11EdgeS004G001082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH1 = N3.frac (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1612a77be07e9558
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH2 = N3.frac (19340705386166388984040458820788504270591106430685576321177741329694697451) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ebaa5b289b6a6034
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8283068900091801798129 : Int) * (19340705386166388984040458820788504270591106430685576321177741329694697451 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-160200395289992818350541430630921704804684941950254362048576311588747576428364186548598432869179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH2) = N3.frac (-160200395289992818350541430630921704804684941950254362048576311588747576428364186548598432869179) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-160200395289992818350541430630921704804684941950254362048576311588747576428364186548598432869179 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH2)) = N3.frac (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH2)) = q11EdgeS004G001082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 1 4 q11EdgeS004G001082F04AtanH2 q11EdgeS004G001082F04AtanH1 q11EdgeS004G001082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9d02f9abaa08440d : q11EdgeS004G001082F04AtanH0 = N3.frac (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanH0_exact : hsum (-q11EdgeS004G001082F04AtanDown ^ 2) 0 6 = q11EdgeS004G001082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge8 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (-8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G001082F04AtanH0 = N3.frac (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d02f9abaa08440d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G001082F04AtanH1 = N3.frac (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1612a77be07e9558
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-8283068900091801798129 : Int) * (116998685789780076076674569547432601188734693903765139260941559495455842188650137691617119482904143 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-323036058538979991908189611304841064970577583989952735238388690147256835685128056270529231523933759140927579667447916149 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH1) = N3.frac (-323036058538979991908189611304841064970577583989952735238388690147256835685128056270529231523933759140927579667447916149) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-323036058538979991908189611304841064970577583989952735238388690147256835685128056270529231523933759140927579667447916149 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH1)) = N3.frac (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G001082F04AtanDown ^ 2)) * q11EdgeS004G001082F04AtanH1)) = q11EdgeS004G001082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G001082F04AtanDown ^ 2) 0 5 q11EdgeS004G001082F04AtanH1 q11EdgeS004G001082F04AtanH0 q11EdgeS004G001082F04AtanH1_exact hBridge33
theorem q11EdgeS004G001082F04AtanP0_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G001082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G001082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4e1600f0b3011f1a : q11EdgeS004G001082F04AtanP1 = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP1_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G001082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP1 = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1600f0b3011f1a
  have hBridge2 : q11EdgeS004G001082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP0 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8283068900091801798129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8283068900091801798129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP0 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 0 q11EdgeS004G001082F04AtanP0 q11EdgeS004G001082F04AtanP1 q11EdgeS004G001082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3210fae835a47a48 : q11EdgeS004G001082F04AtanP2 = N3.frac (68609230403668011238101223746339717667900641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP2_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G001082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP2 = N3.frac (68609230403668011238101223746339717667900641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3210fae835a47a48
  have hBridge2 : q11EdgeS004G001082F04AtanP1 = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4e1600f0b3011f1a
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8283068900091801798129 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (68609230403668011238101223746339717667900641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP1 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (68609230403668011238101223746339717667900641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68609230403668011238101223746339717667900641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (68609230403668011238101223746339717667900641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP1 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 1 q11EdgeS004G001082F04AtanP1 q11EdgeS004G001082F04AtanP2 q11EdgeS004G001082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5a962fac154b6724 : q11EdgeS004G001082F04AtanP3 = N3.frac (568294982615855400530470321414063076145397667621168369308311700689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP3_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G001082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP3 = N3.frac (568294982615855400530470321414063076145397667621168369308311700689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a962fac154b6724
  have hBridge2 : q11EdgeS004G001082F04AtanP2 = N3.frac (68609230403668011238101223746339717667900641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3210fae835a47a48
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68609230403668011238101223746339717667900641 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (568294982615855400530470321414063076145397667621168369308311700689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP2 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (568294982615855400530470321414063076145397667621168369308311700689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (568294982615855400530470321414063076145397667621168369308311700689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (568294982615855400530470321414063076145397667621168369308311700689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP2 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 2 q11EdgeS004G001082F04AtanP2 q11EdgeS004G001082F04AtanP3 q11EdgeS004G001082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_944bf3ec0428b2ae : q11EdgeS004G001082F04AtanP4 = N3.frac (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP4_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G001082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP4 = N3.frac (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_944bf3ec0428b2ae
  have hBridge2 : q11EdgeS004G001082F04AtanP3 = N3.frac (568294982615855400530470321414063076145397667621168369308311700689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5a962fac154b6724
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (568294982615855400530470321414063076145397667621168369308311700689 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP3 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP3 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 3 q11EdgeS004G001082F04AtanP3 q11EdgeS004G001082F04AtanP4 q11EdgeS004G001082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d29e1195fab7e074 : q11EdgeS004G001082F04AtanP5 = N3.frac (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP5_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G001082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP5 = N3.frac (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d29e1195fab7e074
  have hBridge2 : q11EdgeS004G001082F04AtanP4 = N3.frac (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_944bf3ec0428b2ae
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4707226496583603016302806543511982564618154863143409253616777097769526222208460248210881 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP4 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP4 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 4 q11EdgeS004G001082F04AtanP4 q11EdgeS004G001082F04AtanP5 q11EdgeS004G001082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_11971e0115fa86b4 : q11EdgeS004G001082F04AtanP6 = N3.frac (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanP6_exact : (q11EdgeS004G001082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G001082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G001082F04AtanP6 = N3.frac (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11971e0115fa86b4
  have hBridge2 : q11EdgeS004G001082F04AtanP5 = N3.frac (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d29e1195fab7e074
  have hBridge3 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (91011366873 : Int) * (91011366873 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8283068900091801798129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G001082F04AtanDown ^ 2) = (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanDown) := pow_two q11EdgeS004G001082F04AtanDown
  have hBridge10 : (q11EdgeS004G001082F04AtanDown ^ 2) = N3.frac (8283068900091801798129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38990281399539730250870817695554705300574506200376572979320089775444379953166414941260982116963076530983241649 : Int) * (8283068900091801798129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G001082F04AtanP5 * (q11EdgeS004G001082F04AtanDown ^ 2)) = N3.frac (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G001082F04AtanP5 * (q11EdgeS004G001082F04AtanDown ^ 2)) = q11EdgeS004G001082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G001082F04AtanDown ^ 2) 5 q11EdgeS004G001082F04AtanP5 q11EdgeS004G001082F04AtanP6 q11EdgeS004G001082F04AtanP5_exact hBridge19
def q11EdgeS004G001082F04AtanSeries : QI := ⟨((202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Rat) / (715 * 2 ^ 520)), ((202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G001082F04AtanShifted : QI := ⟨((202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Rat) / (715 * 2 ^ 520)), ((202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS004G001082F04AtanPositive : QI := ⟨((69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Rat) / (13637542724609375 * 2 ^ 520)), ((69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS004G001082F04AtanValue : QI := ⟨((204538058327 : Rat) / 137438953472), ((818152233309 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_464e23f7a6f4e01f : q11EdgeS004G001082F04AtanSeries.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_267bc5d614838eb0 : q11EdgeS004G001082F04AtanSeries.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanSeries_exact : atser q11EdgeS004G001082F04AtanRatio = q11EdgeS004G001082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G001082F04AtanRatio q11EdgeS004G001082F04AtanDown q11EdgeS004G001082F04AtanUp q11EdgeS004G001082F04AtanH0 q11EdgeS004G001082F04AtanP6 q11EdgeS004G001082F04AtanSeries
    q11EdgeS004G001082F04AtanDown_exact q11EdgeS004G001082F04AtanUp_exact q11EdgeS004G001082F04AtanH0_exact q11EdgeS004G001082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04AtanDown = N3.frac (91011366873) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G001082F04AtanUp = N3.frac (45505683437) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G001082F04AtanH0 = N3.frac (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d02f9abaa08440d
  have hBridge7 : q11EdgeS004G001082F04AtanP6 = N3.frac (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_11971e0115fa86b4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (91011366873 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91011366873 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G001082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (91011366873 : Int) * (141700707236240992439167364848860812023163241021617340470447875919588362375241137648359965198883646969833746878833664219531 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (12896375052441094844322680176908315559152799102586139097374482049941238695274340870356781259481112004411753901005749292626629052996563 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) = N3.frac (12896375052441094844322680176908315559152799102586139097374482049941238695274340870356781259481112004411753901005749292626629052996563) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (91011366873 : Int) * (322959187266355391897410717881624405056398318477875787019517407740619706243095690034182325455253311735112898742260717263743523074721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) = N3.frac (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat)) = N3.frac (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((12896375052441094844322680176908315559152799102586139097374482049941238695274340870356781259481112004411753901005749292626629052996563 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) - ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat))) = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((12896375052441094844322680176908315559152799102586139097374482049941238695274340870356781259481112004411753901005749292626629052996563 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (29392957077304180541576938423886820113778223619010248186156910007291470109263870368946057532580345899472596223506390408306686479930973923117433 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (202679890144291706171103844599907691601972124803183545851376520521059667065707235404676119517463477378321174226411523317278339646885022274566225019117988808959 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) + ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat))) = N3.frac (202679890144291706171103844599907691601972124803183545851376520521059667065707235404676119517463477378321174226411523317278339646885022274566225019117988808959) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((45505683437 : Int) * 1099511627776 - (91011366873 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G001082F04AtanUp - q11EdgeS004G001082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((202679890144291706171103844599907691601972124803183545851376520521059667065707235404676119517463477378321174226411523317278339646885022274566225019117988808959 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) + ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F04AtanUp - q11EdgeS004G001082F04AtanDown)) = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G001082F04AtanSeries.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_464e23f7a6f4e01f
  have hBridge52 : q11EdgeS004G001082F04AtanSeries.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267bc5d614838eb0
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) - ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat))) = q11EdgeS004G001082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanH0) + ((q11EdgeS004G001082F04AtanDown * q11EdgeS004G001082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G001082F04AtanUp - q11EdgeS004G001082F04AtanDown)) = q11EdgeS004G001082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_900dc5b627c75b80 : q11EdgeS004G001082F04AtanShifted.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fff83066bef3409a : q11EdgeS004G001082F04AtanShifted.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanShifted_exact : atanS q11EdgeS004G001082F04AtanReduced = q11EdgeS004G001082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G001082F04AtanReduced q11EdgeS004G001082F04AtanRatio q11EdgeS004G001082F04AtanIndex q11EdgeS004G001082F04AtanSeries q11EdgeS004G001082F04AtanShifted
    q11EdgeS004G001082F04AtanIndex_exact q11EdgeS004G001082F04AtanRatio_exact q11EdgeS004G001082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04AtanSeries.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_464e23f7a6f4e01f
  have hBridge5 : q11EdgeS004G001082F04AtanSeries.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_267bc5d614838eb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G001082F04AtanSeries.lo) = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G001082F04AtanSeries.hi) = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G001082F04AtanShifted.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_900dc5b627c75b80
  have hBridge17 : q11EdgeS004G001082F04AtanShifted.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff83066bef3409a
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G001082F04AtanSeries.lo) = q11EdgeS004G001082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G001082F04AtanSeries.hi) = q11EdgeS004G001082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G001082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_32585e1c14e8176b : q11EdgeS004G001082F04AtanPositive.lo = N3.frac (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d126894a7cd0628e : q11EdgeS004G001082F04AtanPositive.hi = N3.frac (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G001082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G001082F04AtanPositive_exact : atanP q11EdgeS004G001082F04AtanMagnitude = q11EdgeS004G001082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G001082F04AtanMagnitude q11EdgeS004G001082F04AtanReduced q11EdgeS004G001082F04AtanShifted q11EdgeS004G001082F04AtanPositive
    q11EdgeS004G001082F04AtanReduced_exact q11EdgeS004G001082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04AtanMagnitude = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (1 : Int) * 2980334365950000000000 < (36005527689379137985229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33025193323429137985228 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G001082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G001082F04AtanShifted.lo = N3.frac (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_900dc5b627c75b80
  have hBridge24 : q11EdgeS004G001082F04AtanShifted.hi = N3.frac (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fff83066bef3409a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (202679890146523756384579779045345533621274238711793793523381974893923964291839376197932251935849496242011570985790799573030145382255267577176916143111986284799 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F04AtanShifted.hi) = N3.frac (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (202679890144288472945825341140048118138745497252971030246778429393759189805606433342964100491722893311992590388362581331693753943940108539053432611986445891329 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F04AtanShifted.lo) = N3.frac (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G001082F04AtanPositive.lo = N3.frac (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32585e1c14e8176b
  have hBridge46 : q11EdgeS004G001082F04AtanPositive.hi = N3.frac (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d126894a7cd0628e
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G001082F04AtanShifted.hi) = q11EdgeS004G001082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G001082F04AtanShifted.lo) = q11EdgeS004G001082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G001082F04AtanValue_exact : atanI q11EdgeS004G001082F04AtanArgument = q11EdgeS004G001082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G001082F04AtanArgument q11EdgeS004G001082F04AtanMagnitude q11EdgeS004G001082F04AtanPositive q11EdgeS004G001082F04AtanValue
    q11EdgeS004G001082F04AtanMagnitude_exact q11EdgeS004G001082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04AtanArgument = N3.frac (36005527689379137985229) (2980334365950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2980334365950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2980334365949999999999 rfl
  have hInt7 : (0 : Int) * 2980334365950000000000 ≤ (36005527689379137985229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36005527689379137985229 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G001082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G001082F04AtanPositive.lo = N3.frac (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32585e1c14e8176b
  have hBridge10 : q11EdgeS004G001082F04AtanPositive.hi = N3.frac (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d126894a7cd0628e
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1636304466616 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4417070229877343726316653999347779981183720314843993746143335592857772663296640354351678093063485876816798320442378390704783636478698276139242208081687989843059503964094464 rfl
  have hInt13 : (69662356071893281372374528382155739891897562536866878095252726718785559124500909381559912070076065224383583499627015761766617166191270180164472407703225968606025887120124989 : Int) * 1099511627776 < ((1636304466616 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42392415463037485014871958665286887895514260943571832743467730970916940625290205780479084227196943570440881262581730624727023132127462844523355736446388810156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS004G001082F04AtanPositive.lo) = N3.frac (1636304466616) 1099511627776 := root129_rdn_cert (1636304466616 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1636304466618 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4484876135807853652701729171637066822654657894331628951017471875970163869928591207459957834003835653279503178944705239965496140107447316520811078228872658188546876477800447 rfl
  have hInt17 : (69662356071935916020717142817786173553321415250207270277650047677860932448046852570957005077820852690875054903800114674165113957934118215440214730332678366797191354870109123 : Int) * 1099511627776 ≤ (1636304466618 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42324609557106975088486883492997601054043323364084197538593594687804549418658254927370804486256593793978176404079403775466310628498713804141786866299204141811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS004G001082F04AtanPositive.hi) = N3.frac (1636304466618) 1099511627776 := root129_rup_cert (1636304466618 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G001082F04AtanValue.lo = N3.frac (204538058327) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G001082F04AtanValue.hi = N3.frac (818152233309) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1636304466616 : Int) * 137438953472 = (204538058327 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G001082F04AtanPositive.lo) = q11EdgeS004G001082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1636304466618 : Int) * 549755813888 = (818152233309 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G001082F04AtanPositive.hi) = q11EdgeS004G001082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G001082F04 : EV := ⟨⟨((3838453898343 : Rat) / 549755813888), ((1919226949447 : Rat) / 274877906944)⟩, ⟨((4204738350765 : Rat) / 2199023255552), ((4204738351091 : Rat) / 2199023255552)⟩, ⟨((204538058327 : Rat) / 137438953472), ((818152233309 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G001082F04AtU_exact : edge q11EdgeS004G001082F04U q11EdgeS004G001082Y = q11EdgeS004G001082F04 := by
  refine q11Edge082_exact q11EdgeS004G001082F04U q11EdgeS004G001082Y q11EdgeS004G001082F04LogArgument q11EdgeS004G001082F04AtanArgument q11EdgeS004G001082F04LogValue q11EdgeS004G001082F04AtanValue q11EdgeS004G001082F04
    q11EdgeS004G001082F04LogArgument_exact q11EdgeS004G001082F04AtanArgument_exact q11EdgeS004G001082F04LogValue_exact q11EdgeS004G001082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G001082F04U = N3.frac (36005527689379137985229) (5338757572619232605000) := rfl
  have hBridge5 : q11EdgeS004G001082Y = N3.frac (596066873190000000) (1067751514523846521) := rfl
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
  have hInt17 : 0 < (5338757572619232605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5338757572619232604999 rfl
  have hInt18 : (0 : Int) * 5338757572619232605000 ≤ (36005527689379137985229 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36005527689379137985229 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G001082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1067751514523846521 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067751514523846520 rfl
  have hInt22 : (0 : Int) * 1067751514523846521 ≤ (596066873190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596066873190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G001082F04LogValue.lo = N3.frac (4204738350765) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G001082F04LogValue.hi = N3.frac (4204738351091) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4204738350765 : Int) * (2199023255552 : Int) = (4204738350765 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) = N3.frac (4204738350765) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4204738351091 : Int) * (2199023255552 : Int) = (4204738351091 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) = N3.frac (4204738351091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G001082F04AtanValue.lo = N3.frac (204538058327) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G001082F04AtanValue.hi = N3.frac (818152233309) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4204738350765 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2005715095213 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) - (1 : Rat)) = N3.frac (2005715095213) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36005527689379137985229 : Int) * (2005715095213 : Int) * (11740052057944037938735045672960000 : Int) = (72216830397697385632899448722608777 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) - (1 : Rat))) = N3.frac (72216830397697385632899448722608777) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (596066873190000000 : Int) * (204538058327 : Int) * (1146489458783597454954594304 : Int) = (952487194338505723071328125 : Int) * 1067751514523846521 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.lo) = N3.frac (952487194338505723071328125) (1146489458783597454954594304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1146489458783597454954594304 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((72216830397697385632899448722608777 : Int) * 1146489458783597454954594304 + (952487194338505723071328125 : Int) * 11740052057944037938735045672960000) * (11740052057944037938735045672960000 : Int) = (81970299267723684237149848722608777 : Int) * 11740052057944037938735045672960000 * 1146489458783597454954594304 := rfl
  have hBridge57 : ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.lo)) = N3.frac (81970299267723684237149848722608777) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4204738351091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2005715095539 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) - (1 : Rat)) = N3.frac (2005715095539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5338757572619232605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (286342733120586291188659650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36005527689379137985229 : Int) * (2005715095539 : Int) * (286342733120586291188659650560000 : Int) = (1761386107547199699015537748921791 : Int) * 5338757572619232605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) - (1 : Rat))) = N3.frac (1761386107547199699015537748921791) (286342733120586291188659650560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1067751514523846521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (596066873190000000 : Int) * (818152233309 : Int) * (4585957835134389819818377216 : Int) = (3809948777358679664732109375 : Int) * 1067751514523846521 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.hi) = N3.frac (3809948777358679664732109375) (4585957835134389819818377216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (286342733120586291188659650560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4585957835134389819818377216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11740052057944037938735045672960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1761386107547199699015537748921791 : Int) * 4585957835134389819818377216 + (3809948777358679664732109375 : Int) * 286342733120586291188659650560000) * (11740052057944037938735045672960000 : Int) = (81970299279473407601351247705793431 : Int) * 286342733120586291188659650560000 * 4585957835134389819818377216 := rfl
  have hBridge77 : ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.hi)) = N3.frac (81970299279473407601351247705793431) (11740052057944037938735045672960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7676907796686 : Int) * 11740052057944037938735045672960000 ≤ (81970299267723684237149848722608777 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10624578432010448692798964684029952 rfl
  have hInt80 : (81970299267723684237149848722608777 : Int) * 1099511627776 < ((7676907796686 : Int)+1) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1115473625933589245936080988930047 rfl
  have hBridge81 : (rdn ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.lo))) = N3.frac (7676907796686) 1099511627776 := root129_rdn_cert (7676907796686 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11740052057944037938735045672960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7676907797788 : Int)-1) * 11740052057944037938735045672960000 < (81970299279473407601351247705793431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3784724726403760443303850678419455 rfl
  have hInt84 : (81970299279473407601351247705793431 : Int) * 1099511627776 ≤ (7676907797788 : Int) * 11740052057944037938735045672960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7955327331540277495431194994540544 rfl
  have hBridge85 : (rup ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.hi))) = N3.frac (7676907797788) 1099511627776 := root129_rup_cert (7676907797788 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G001082F04.g.lo = N3.frac (3838453898343) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7676907796686 : Int) * 549755813888 = (3838453898343 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.lo))) = q11EdgeS004G001082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G001082F04.g.hi = N3.frac (1919226949447) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7676907797788 : Int) * 274877906944 = (1919226949447 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G001082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G001082Y * q11EdgeS004G001082F04AtanValue.hi))) = q11EdgeS004G001082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G001082F04.l.lo = N3.frac (4204738350765) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4204738350765 : Int) * 2199023255552 = (4204738350765 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.lo) = q11EdgeS004G001082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G001082F04.l.hi = N3.frac (4204738351091) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4204738351091 : Int) * 2199023255552 = (4204738351091 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G001082F04LogValue.hi) = q11EdgeS004G001082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G001082F04.a.lo = N3.frac (204538058327) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (204538058327 : Int) * 137438953472 = (204538058327 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G001082F04AtanValue.lo = q11EdgeS004G001082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G001082F04.a.hi = N3.frac (818152233309) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (818152233309 : Int) * 549755813888 = (818152233309 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G001082F04AtanValue.hi = q11EdgeS004G001082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G001082F04_exact : edge (q11EdgeS004G001082X + frequencyEdge 4) q11EdgeS004G001082Y = q11EdgeS004G001082F04 := by
  rw [q11EdgeS004G001082F04U_exact]
  exact q11EdgeS004G001082F04AtU_exact

end Li2Lean.P0.Q11Data
end
