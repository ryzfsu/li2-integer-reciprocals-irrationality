/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082F03U : Rat := ((29637992873056268075709 : Rat) / 5031641552646805205000)
def q11EdgeS002G023082F03LogArgument : Rat := ((879240278874509695660387198940257993755852681 : Rat) / 25317416714321952595474113293215092025000000)
def q11EdgeS002G023082F03AtanArgument : Rat := ((9879330957685422691903 : Rat) / 303618424850000000000)
theorem q11EdgeS002G023082F03U_exact : q11EdgeS002G023082X + frequencyEdge 3 = q11EdgeS002G023082F03U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 2 + (7 : Int) * 5031641552646805205000) * (5031641552646805205000 : Int) = (29637992873056268075709 : Int) * 5031641552646805205000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G023082X + frequencyEdge 3) = N3.frac (29637992873056268075709) (5031641552646805205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082F03U = N3.frac (29637992873056268075709) (5031641552646805205000) := rfl
  have hInt9 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29637992873056268075709 : Int) * 5031641552646805205000 = (29637992873056268075709 : Int) * 5031641552646805205000 := rfl
  have hBridge12 : (q11EdgeS002G023082X + frequencyEdge 3) = q11EdgeS002G023082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082F03LogArgument_exact : q11EdgeS002G023082F03U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082F03LogArgument := by
  have hBridge1 : q11EdgeS002G023082F03U = N3.frac (29637992873056268075709) (5031641552646805205000) := rfl
  have hInt2 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29637992873056268075709 : Int) * (29637992873056268075709 : Int) * (25317416714321952595474113293215092025000000 : Int) = (878410621543334139782684698940257993755852681 : Int) * 5031641552646805205000 * 5031641552646805205000 := rfl
  have hBridge6 : (q11EdgeS002G023082F03U * q11EdgeS002G023082F03U) = N3.frac (878410621543334139782684698940257993755852681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03U ^ 2) = (q11EdgeS002G023082F03U * q11EdgeS002G023082F03U) := pow_two q11EdgeS002G023082F03U
  have hBridge8 : (q11EdgeS002G023082F03U ^ 2) = N3.frac (878410621543334139782684698940257993755852681) (25317416714321952595474113293215092025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((878410621543334139782684698940257993755852681 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 25317416714321952595474113293215092025000000) * (25317416714321952595474113293215092025000000 : Int) = (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082F03U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082F03LogArgument = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := rfl
  have hInt23 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 = (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 := rfl
  have hBridge26 : ((q11EdgeS002G023082F03U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082F03AtanArgument_exact : q11EdgeS002G023082F03U / q11EdgeS002G023082Y = q11EdgeS002G023082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G023082F03U = N3.frac (29637992873056268075709) (5031641552646805205000) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29637992873056268075709 : Int) * 1006328310529361041 * (303618424850000000000 : Int) = (9879330957685422691903 : Int) * 5031641552646805205000 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082F03U / q11EdgeS002G023082Y) = N3.frac (9879330957685422691903) (303618424850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082F03AtanArgument = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hInt10 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9879330957685422691903 : Int) * 303618424850000000000 = (9879330957685422691903 : Int) * 303618424850000000000 := rfl
  have hBridge13 : (q11EdgeS002G023082F03U / q11EdgeS002G023082Y) = q11EdgeS002G023082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082F03LogK : Int := 5
def q11EdgeS002G023082F03LogDown : Rat := ((596634054051 : Rat) / 549755813888)
def q11EdgeS002G023082F03LogUp : Rat := ((1193268108103 : Rat) / 1099511627776)
def q11EdgeS002G023082F03LogY : Rat := ((46878240163 : Rat) / 1146389867939)
theorem q11EdgeS002G023082F03LogK_exact : logRed q11EdgeS002G023082F03LogArgument = q11EdgeS002G023082F03LogK := by
  have hBridge1 : q11EdgeS002G023082F03LogArgument = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := rfl
  have hInt2 : (25317416714321952595474113293215092025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7302723445562644435597213809836925494542279 : Int) * 879240278874509695660387198940257993755852681 + (253613892415321886814569746503486618068159338 : Int) * 25317416714321952595474113293215092025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082F03LogArgument.num = (879240278874509695660387198940257993755852681 : Int) ∧ q11EdgeS002G023082F03LogArgument.den = (25317416714321952595474113293215092025000000 : Nat) := N3.canonical hInt2 (-7302723445562644435597213809836925494542279) (253613892415321886814569746503486618068159338) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 879240278874509695660387198940257993755852681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (879240278874509695660387198940257993755852681 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 879240278874509695660387198940257993755852681 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25317416714321952595474113293215092025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25317416714321952595474113293215092025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25317416714321952595474113293215092025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (879240278874509695660387198940257993755852681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082F03LogArgument / pow2z (5 : Int)) = N3.frac (879240278874509695660387198940257993755852681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (810157334858302483055171625382882944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810157334858302483055171625382882944799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (879240278874509695660387198940257993755852681 : Int) * 3 ≤ (4 : Int) * 810157334858302483055171625382882944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 602908502809680845239524904710757797932441957 rfl
  have hBridge42 : (q11EdgeS002G023082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (810157334858302483055171625382882944800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810157334858302483055171625382882944799999999 rfl
  have hInt45 : (2 : Int) * 810157334858302483055171625382882944800000000 ≤ (879240278874509695660387198940257993755852681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017406166906924120870818346055008091667558043 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G023082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G023082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 879240278874509695660387198940257993755852681 : Int) - (Nat.log2 25317416714321952595474113293215092025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G023082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G023082F03LogDown_exact : rdn (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK) = q11EdgeS002G023082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogArgument = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879240278874509695660387198940257993755852681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK) = N3.frac (879240278874509695660387198940257993755852681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810157334858302483055171625382882944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1193268108102 : Int) * 810157334858302483055171625382882944800000000 ≤ (879240278874509695660387198940257993755852681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211240506953134081691195975875126443563667456 rfl
  have hInt18 : (879240278874509695660387198940257993755852681 : Int) * 1099511627776 < ((1193268108102 : Int)+1) * 810157334858302483055171625382882944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598916827905168401363975649507756501236332543 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK)) = N3.frac (1193268108102) 1099511627776 := root129_rdn_cert (1193268108102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F03LogDown = N3.frac (596634054051) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193268108102 : Int) * 549755813888 = (596634054051 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK)) = q11EdgeS002G023082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F03LogUp_exact : rup (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK) = q11EdgeS002G023082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G023082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G023082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogArgument = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := rfl
  have hInt10 : (25317416714321952595474113293215092025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (810157334858302483055171625382882944800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (879240278874509695660387198940257993755852681 : Int) * 1 * (810157334858302483055171625382882944800000000 : Int) = (879240278874509695660387198940257993755852681 : Int) * 25317416714321952595474113293215092025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK) = N3.frac (879240278874509695660387198940257993755852681) (810157334858302483055171625382882944800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (810157334858302483055171625382882944800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1193268108103 : Int)-1) * 810157334858302483055171625382882944800000000 < (879240278874509695660387198940257993755852681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211240506953134081691195975875126443563667455 rfl
  have hInt18 : (879240278874509695660387198940257993755852681 : Int) * 1099511627776 ≤ (1193268108103 : Int) * 810157334858302483055171625382882944800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 598916827905168401363975649507756501236332544 rfl
  have hBridge19 : (rup (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK)) = N3.frac (1193268108103) 1099511627776 := root129_rup_cert (1193268108103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082F03LogUp = N3.frac (1193268108103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1193268108103 : Int) * 1099511627776 = (1193268108103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082F03LogArgument / pow2z q11EdgeS002G023082F03LogK)) = q11EdgeS002G023082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082F03LogY_exact : logCoordinate q11EdgeS002G023082F03LogDown = q11EdgeS002G023082F03LogY := by
  have hBridge1 : q11EdgeS002G023082F03LogDown = N3.frac (596634054051) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((596634054051 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (46878240163 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082F03LogDown - (1 : Rat)) = N3.frac (46878240163) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((596634054051 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1146389867939 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082F03LogDown + (1 : Rat)) = N3.frac (1146389867939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46878240163 : Int) * 549755813888 * (1146389867939 : Int) = (46878240163 : Int) * 549755813888 * (1146389867939 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082F03LogDown - (1 : Rat)) / (q11EdgeS002G023082F03LogDown + (1 : Rat))) = N3.frac (46878240163) (1146389867939) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082F03LogDown = ((q11EdgeS002G023082F03LogDown - (1 : Rat)) / (q11EdgeS002G023082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082F03LogDown = N3.frac (46878240163) (1146389867939) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt23 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46878240163 : Int) * 1146389867939 = (46878240163 : Int) * 1146389867939 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082F03LogDown = q11EdgeS002G023082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082F03LogH0 : Rat := ((13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788 : Rat) / 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465)
def q11EdgeS002G023082F03LogH1 : Rat := ((3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867 : Rat) / 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665)
def q11EdgeS002G023082F03LogH2 : Rat := ((1574875965989295022591598545396108276790988465935791683392398652739950590048 : Rat) / 7864973669264150751665524758693437814524306421681286453916885598205305440865)
def q11EdgeS002G023082F03LogH3 : Rat := ((171210259461861135053804811170017735051906783673375 : Rat) / 1196913018346677872030767805143812586342446602991813)
def q11EdgeS002G023082F03LogH4 : Rat := ((14476085147052195617584052 : Rat) / 130106763202006588150664379)
def q11EdgeS002G023082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F03LogP1 : Rat := ((2197569400779906266569 : Rat) / 1314209729313197860107721)
def q11EdgeS002G023082F03LogP2 : Rat := ((4829311271244156293168808561833596087031761 : Rat) / 1727147212621468790809188752011273573365723813841)
def q11EdgeS002G023082F03LogP3 : Rat := ((10612746676527667922340823952207130376762256910985867918435498009 : Rat) / 2269833670783304690235360680719606872878587711884931155531568715210766361)
def q11EdgeS002G023082F03LogP4 : Rat := ((23322247354565848918031027282102505213524361202042749311552953107726505259639422761121 : Rat) / 2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281)
def q11EdgeS002G023082F03LogP5 : Rat := ((51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849 : Rat) / 3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601)
def q11EdgeS002G023082F03LogP6 : Rat := ((112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081 : Rat) / 5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321)
theorem q11EdgeS002G023082F03LogH6_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 6 0 = q11EdgeS002G023082F03LogH6 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082F03LogH5_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 5 1 = q11EdgeS002G023082F03LogH5 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1314209729313197860107721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH6)) = q11EdgeS002G023082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 5 0 q11EdgeS002G023082F03LogH6 q11EdgeS002G023082F03LogH5 q11EdgeS002G023082F03LogH6_exact hBridge32
theorem q11EdgeS002G023082F03LogH4_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 4 2 = q11EdgeS002G023082F03LogH4 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH4 = N3.frac (14476085147052195617584052) (130106763202006588150664379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14456307022445176461184931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (1 : Int) * (14456307022445176461184931 : Int) = (2197569400779906266569 : Int) * 1314209729313197860107721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH5) = N3.frac (2197569400779906266569) (14456307022445176461184931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14456307022445176461184931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (130106763202006588150664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14456307022445176461184931 + (2197569400779906266569 : Int) * 9) * (130106763202006588150664379 : Int) = (14476085147052195617584052 : Int) * 9 * 14456307022445176461184931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH5)) = N3.frac (14476085147052195617584052) (130106763202006588150664379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (130106763202006588150664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (130106763202006588150664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14476085147052195617584052 : Int) * 130106763202006588150664379 = (14476085147052195617584052 : Int) * 130106763202006588150664379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH5)) = q11EdgeS002G023082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 4 1 q11EdgeS002G023082F03LogH5 q11EdgeS002G023082F03LogH4 q11EdgeS002G023082F03LogH5_exact hBridge32
theorem q11EdgeS002G023082F03LogH3_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 3 3 = q11EdgeS002G023082F03LogH3 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH3 = N3.frac (171210259461861135053804811170017735051906783673375) (1196913018346677872030767805143812586342446602991813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH4 = N3.frac (14476085147052195617584052) (130106763202006588150664379) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (130106763202006588150664379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (170987574049525410290109686449116083763206657570259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (14476085147052195617584052 : Int) * (170987574049525410290109686449116083763206657570259 : Int) = (31812201762246394813589245843093041242875157588 : Int) * 1314209729313197860107721 * 130106763202006588150664379 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH4) = N3.frac (31812201762246394813589245843093041242875157588) (170987574049525410290109686449116083763206657570259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (170987574049525410290109686449116083763206657570259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1196913018346677872030767805143812586342446602991813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 170987574049525410290109686449116083763206657570259 + (31812201762246394813589245843093041242875157588 : Int) * 7) * (1196913018346677872030767805143812586342446602991813 : Int) = (171210259461861135053804811170017735051906783673375 : Int) * 7 * 170987574049525410290109686449116083763206657570259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH4)) = N3.frac (171210259461861135053804811170017735051906783673375) (1196913018346677872030767805143812586342446602991813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1196913018346677872030767805143812586342446602991813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1196913018346677872030767805143812586342446602991813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (171210259461861135053804811170017735051906783673375 : Int) * 1196913018346677872030767805143812586342446602991813 = (171210259461861135053804811170017735051906783673375 : Int) * 1196913018346677872030767805143812586342446602991813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH4)) = q11EdgeS002G023082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 3 2 q11EdgeS002G023082F03LogH4 q11EdgeS002G023082F03LogH3 q11EdgeS002G023082F03LogH4_exact hBridge32
theorem q11EdgeS002G023082F03LogH2_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 2 4 = q11EdgeS002G023082F03LogH2 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH2 = N3.frac (1574875965989295022591598545396108276790988465935791683392398652739950590048) (7864973669264150751665524758693437814524306421681286453916885598205305440865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH3 = N3.frac (171210259461861135053804811170017735051906783673375) (1196913018346677872030767805143812586342446602991813) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1196913018346677872030767805143812586342446602991813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1572994733852830150333104951738687562904861284336257290783377119641061088173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (171210259461861135053804811170017735051906783673375 : Int) * (1572994733852830150333104951738687562904861284336257290783377119641061088173 : Int) = (376246427292974451698718731484142777225436319906878521804306619777900375 : Int) * 1314209729313197860107721 * 1196913018346677872030767805143812586342446602991813 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH3) = N3.frac (376246427292974451698718731484142777225436319906878521804306619777900375) (1572994733852830150333104951738687562904861284336257290783377119641061088173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1572994733852830150333104951738687562904861284336257290783377119641061088173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7864973669264150751665524758693437814524306421681286453916885598205305440865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1572994733852830150333104951738687562904861284336257290783377119641061088173 + (376246427292974451698718731484142777225436319906878521804306619777900375 : Int) * 5) * (7864973669264150751665524758693437814524306421681286453916885598205305440865 : Int) = (1574875965989295022591598545396108276790988465935791683392398652739950590048 : Int) * 5 * 1572994733852830150333104951738687562904861284336257290783377119641061088173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH3)) = N3.frac (1574875965989295022591598545396108276790988465935791683392398652739950590048) (7864973669264150751665524758693437814524306421681286453916885598205305440865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7864973669264150751665524758693437814524306421681286453916885598205305440865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7864973669264150751665524758693437814524306421681286453916885598205305440865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1574875965989295022591598545396108276790988465935791683392398652739950590048 : Int) * 7864973669264150751665524758693437814524306421681286453916885598205305440865 = (1574875965989295022591598545396108276790988465935791683392398652739950590048 : Int) * 7864973669264150751665524758693437814524306421681286453916885598205305440865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH3)) = q11EdgeS002G023082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 2 3 q11EdgeS002G023082F03LogH3 q11EdgeS002G023082F03LogH2 q11EdgeS002G023082F03LogH3_exact hBridge32
theorem q11EdgeS002G023082F03LogH1_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 1 5 = q11EdgeS002G023082F03LogH1 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH1 = N3.frac (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867) (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH2 = N3.frac (1574875965989295022591598545396108276790988465935791683392398652739950590048) (7864973669264150751665524758693437814524306421681286453916885598205305440865) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7864973669264150751665524758693437814524306421681286453916885598205305440865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (1574875965989295022591598545396108276790988465935791683392398652739950590048 : Int) * (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) = (3460899232881771104163564162136706560528136317907578054608747396528426888093549698317864326505312 : Int) * 1314209729313197860107721 * 7864973669264150751665524758693437814524306421681286453916885598205305440865 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH2) = N3.frac (3460899232881771104163564162136706560528136317907578054608747396528426888093549698317864326505312) (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 + (3460899232881771104163564162136706560528136317907578054608747396528426888093549698317864326505312 : Int) * 3) * (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) = (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867 : Int) * 3 * 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH2)) = N3.frac (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867) (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867 : Int) * 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 = (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867 : Int) * 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH2)) = q11EdgeS002G023082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 1 4 q11EdgeS002G023082F03LogH2 q11EdgeS002G023082F03LogH1 q11EdgeS002G023082F03LogH2_exact hBridge32
theorem q11EdgeS002G023082F03LogH0_exact : hsum (q11EdgeS002G023082F03LogY ^ 2) 0 6 = q11EdgeS002G023082F03LogH0 := by
  have hBridge1 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt2 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge6 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge8 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082F03LogH0 = N3.frac (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788) (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082F03LogH1 = N3.frac (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867) (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665) := rfl
  have hInt19 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2197569400779906266569 : Int) * (3448869204879237808363696301005846932435296175795917144403505594731556558596933387643167283091644867 : Int) * (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) = (7579129431934738408445284979606878704838099676381621193101281989875867608404719977908362739652504389124601668099182551323 : Int) * 1314209729313197860107721 * 10336224916939068111778598210531130677624304118434028699046690542005084395126519513834548256295418665 := rfl
  have hBridge23 : ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH1) = N3.frac (7579129431934738408445284979606878704838099676381621193101281989875867608404719977908362739652504389124601668099182551323) (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 + (7579129431934738408445284979606878704838099676381621193101281989875867608404719977908362739652504389124601668099182551323 : Int) * 1) * (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) = (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788 : Int) * 1 * 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH1)) = N3.frac (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788) (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788 : Int) * 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 = (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788 : Int) * 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082F03LogY ^ 2) * q11EdgeS002G023082F03LogH1)) = q11EdgeS002G023082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 0 5 q11EdgeS002G023082F03LogH1 q11EdgeS002G023082F03LogH0 q11EdgeS002G023082F03LogH1_exact hBridge32
theorem q11EdgeS002G023082F03LogP0_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F03LogP0 := by
  have hBridge1 : q11EdgeS002G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082F03LogP1_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F03LogP1 := by
  have hBridge1 : q11EdgeS002G023082F03LogP1 = N3.frac (2197569400779906266569) (1314209729313197860107721) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2197569400779906266569 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP0 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2197569400779906266569 : Int) * 1314209729313197860107721 = (2197569400779906266569 : Int) * 1314209729313197860107721 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP0 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 0 q11EdgeS002G023082F03LogP0 q11EdgeS002G023082F03LogP1 q11EdgeS002G023082F03LogP0_exact hBridge19
theorem q11EdgeS002G023082F03LogP2_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F03LogP2 := by
  have hBridge1 : q11EdgeS002G023082F03LogP2 = N3.frac (4829311271244156293168808561833596087031761) (1727147212621468790809188752011273573365723813841) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP1 = N3.frac (2197569400779906266569) (1314209729313197860107721) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1727147212621468790809188752011273573365723813841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2197569400779906266569 : Int) * (2197569400779906266569 : Int) * (1727147212621468790809188752011273573365723813841 : Int) = (4829311271244156293168808561833596087031761 : Int) * 1314209729313197860107721 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP1 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (4829311271244156293168808561833596087031761) (1727147212621468790809188752011273573365723813841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1727147212621468790809188752011273573365723813841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1727147212621468790809188752011273573365723813841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4829311271244156293168808561833596087031761 : Int) * 1727147212621468790809188752011273573365723813841 = (4829311271244156293168808561833596087031761 : Int) * 1727147212621468790809188752011273573365723813841 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP1 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 1 q11EdgeS002G023082F03LogP1 q11EdgeS002G023082F03LogP2 q11EdgeS002G023082F03LogP1_exact hBridge19
theorem q11EdgeS002G023082F03LogP3_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F03LogP3 := by
  have hBridge1 : q11EdgeS002G023082F03LogP3 = N3.frac (10612746676527667922340823952207130376762256910985867918435498009) (2269833670783304690235360680719606872878587711884931155531568715210766361) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP2 = N3.frac (4829311271244156293168808561833596087031761) (1727147212621468790809188752011273573365723813841) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (1727147212621468790809188752011273573365723813841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2269833670783304690235360680719606872878587711884931155531568715210766361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4829311271244156293168808561833596087031761 : Int) * (2197569400779906266569 : Int) * (2269833670783304690235360680719606872878587711884931155531568715210766361 : Int) = (10612746676527667922340823952207130376762256910985867918435498009 : Int) * 1727147212621468790809188752011273573365723813841 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP2 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (10612746676527667922340823952207130376762256910985867918435498009) (2269833670783304690235360680719606872878587711884931155531568715210766361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2269833670783304690235360680719606872878587711884931155531568715210766361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2269833670783304690235360680719606872878587711884931155531568715210766361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10612746676527667922340823952207130376762256910985867918435498009 : Int) * 2269833670783304690235360680719606872878587711884931155531568715210766361 = (10612746676527667922340823952207130376762256910985867918435498009 : Int) * 2269833670783304690235360680719606872878587711884931155531568715210766361 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP2 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 2 q11EdgeS002G023082F03LogP2 q11EdgeS002G023082F03LogP3 q11EdgeS002G023082F03LogP2_exact hBridge19
theorem q11EdgeS002G023082F03LogP4_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F03LogP4 := by
  have hBridge1 : q11EdgeS002G023082F03LogP4 = N3.frac (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121) (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP3 = N3.frac (10612746676527667922340823952207130376762256910985867918435498009) (2269833670783304690235360680719606872878587711884931155531568715210766361) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (2269833670783304690235360680719606872878587711884931155531568715210766361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10612746676527667922340823952207130376762256910985867918435498009 : Int) * (2197569400779906266569 : Int) * (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 : Int) = (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121 : Int) * 2269833670783304690235360680719606872878587711884931155531568715210766361 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP3 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121) (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121 : Int) * 2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 = (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121 : Int) * 2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP3 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 3 q11EdgeS002G023082F03LogP3 q11EdgeS002G023082F03LogP4 q11EdgeS002G023082F03LogP3_exact hBridge19
theorem q11EdgeS002G023082F03LogP5_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F03LogP5 := by
  have hBridge1 : q11EdgeS002G023082F03LogP5 = N3.frac (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849) (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP4 = N3.frac (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121) (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23322247354565848918031027282102505213524361202042749311552953107726505259639422761121 : Int) * (2197569400779906266569 : Int) * (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 : Int) = (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849 : Int) * 2983037494066109123168426611985896299458673627253687936232811123233790590224103755796406423173281 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP4 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849) (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849 : Int) * 3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 = (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849 : Int) * 3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP4 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 4 q11EdgeS002G023082F03LogP4 q11EdgeS002G023082F03LogP5 q11EdgeS002G023082F03LogP4_exact hBridge19
theorem q11EdgeS002G023082F03LogP6_exact : (q11EdgeS002G023082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F03LogP6 := by
  have hBridge1 : q11EdgeS002G023082F03LogP6 = N3.frac (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081) (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321) := rfl
  have hBridge2 : q11EdgeS002G023082F03LogP5 = N3.frac (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849) (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601) := rfl
  have hBridge3 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hInt4 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge8 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge10 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge9.trans hBridge8
  have hInt11 : (3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51252257143814026729586281831243319714669950325998006090555629941084330205316355278074143502156120635263849 : Int) * (2197569400779906266569 : Int) * (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 : Int) = (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081 : Int) * 3920336897607741338606209416895495902831545468614624710695372507710592958981123585725270837475344711157119714689309002601 * 1314209729313197860107721 := rfl
  have hBridge15 : (q11EdgeS002G023082F03LogP5 * (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081) (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081 : Int) * 5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 = (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081 : Int) * 5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 := rfl
  have hBridge19 : (q11EdgeS002G023082F03LogP5 * (q11EdgeS002G023082F03LogY ^ 2)) = q11EdgeS002G023082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03LogY ^ 2) 5 q11EdgeS002G023082F03LogP5 q11EdgeS002G023082F03LogP6 q11EdgeS002G023082F03LogP5_exact hBridge19
def q11EdgeS002G023082F03LogPositive : QI := ⟨((3900589680897 : Rat) / 1099511627776), ((3900589680899 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082F03LogPositive_exact : logPos q11EdgeS002G023082F03LogArgument q11EdgeS002G023082F03LogK = q11EdgeS002G023082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082F03LogArgument q11EdgeS002G023082F03LogK q11EdgeS002G023082F03LogDown q11EdgeS002G023082F03LogUp q11EdgeS002G023082F03LogY q11EdgeS002G023082F03LogH0 q11EdgeS002G023082F03LogP6 q11EdgeS002G023082F03LogPositive
    q11EdgeS002G023082F03LogDown_exact q11EdgeS002G023082F03LogUp_exact q11EdgeS002G023082F03LogY_exact q11EdgeS002G023082F03LogH0_exact q11EdgeS002G023082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03LogDown = N3.frac (596634054051) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082F03LogUp = N3.frac (1193268108103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082F03LogY = N3.frac (46878240163) (1146389867939) := rfl
  have hBridge7 : q11EdgeS002G023082F03LogH0 = N3.frac (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788) (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465) := rfl
  have hBridge8 : q11EdgeS002G023082F03LogP6 = N3.frac (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081) (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (596634054051 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596634054050 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1146389867939 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1146389867938 rfl
  have hInt15 : (0 : Int) * 1146389867939 ≤ (46878240163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 46878240163 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G023082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46878240163 : Int) * (13591546479642758476678960914522500182016143148426056243752567021207080470477997944515971814591721928548544413066554876563788 : Int) * (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) = (637147780059270422313560364400275877999763972054903620041578505167899032451134619050440075513769648358212190999805834806576074053017444 : Int) * 1146389867939 * 13583967350210823738270515629542893303311305048749674622559465739217204602869593224538063451852069424159419811398455694012465 := rfl
  have hBridge21 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0) = N3.frac (637147780059270422313560364400275877999763972054903620041578505167899032451134619050440075513769648358212190999805834806576074053017444) (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (637147780059270422313560364400275877999763972054903620041578505167899032451134619050440075513769648358212190999805834806576074053017444 : Int) * (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) = (1274295560118540844627120728800551755999527944109807240083157010335798064902269238100880151027539296716424381999611669613152148106034888 : Int) * 1 * 15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) = N3.frac (1274295560118540844627120728800551755999527944109807240083157010335798064902269238100880151027539296716424381999611669613152148106034888) (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5906366703513638627889656071660263419275051637246627159910231420163704409523767597598244150091623877397089539534655978444520737651213214043873086294443506419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46878240163 : Int) * (112630392020149060953987244512042293356338627914023117944420470745274091556853973076640504572024327813903326135041609039842964081 : Int) * (5906366703513638627889656071660263419275051637246627159910231420163704409523767597598244150091623877397089539534655978444520737651213214043873086294443506419 : Int) = (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 1146389867939 * 5152144893021611620143850033127681368600372347962211641891383438429934552830497979698564927349162805026979242842803729540578742408414688929182321 := rfl
  have hBridge31 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) = N3.frac (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203) (5906366703513638627889656071660263419275051637246627159910231420163704409523767597598244150091623877397089539534655978444520737651213214043873086294443506419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1146389867939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (46878240163 : Int) * (46878240163 : Int) * (1314209729313197860107721 : Int) = (2197569400779906266569 : Int) * 1146389867939 * 1146389867939 := rfl
  have hBridge36 : (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) = N3.frac (2197569400779906266569) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G023082F03LogY ^ 2) = (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogY) := pow_two q11EdgeS002G023082F03LogY
  have hBridge38 : (q11EdgeS002G023082F03LogY ^ 2) = N3.frac (2197569400779906266569) (1314209729313197860107721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1314209729313197860107721 - (2197569400779906266569 : Int) * 1) * (1314209729313197860107721 : Int) = (1312012159912417953841152 : Int) * 1 * 1314209729313197860107721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2)) = N3.frac (1312012159912417953841152) (1314209729313197860107721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5906366703513638627889656071660263419275051637246627159910231420163704409523767597598244150091623877397089539534655978444520737651213214043873086294443506419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1314209729313197860107721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5896490311300190334181889352836417318961381254941840130229349118231833213768901193785799355951448625371055341876123504752054256197015564264760891346442518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1312012159912417953841152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 1314209729313197860107721 * (5896490311300190334181889352836417318961381254941840130229349118231833213768901193785799355951448625371055341876123504752054256197015564264760891346442518528 : Int) = (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 5906366703513638627889656071660263419275051637246627159910231420163704409523767597598244150091623877397089539534655978444520737651213214043873086294443506419 * (1312012159912417953841152 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))) = N3.frac (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203) (5896490311300190334181889352836417318961381254941840130229349118231833213768901193785799355951448625371055341876123504752054256197015564264760891346442518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5896490311300190334181889352836417318961381254941840130229349118231833213768901193785799355951448625371055341876123504752054256197015564264760891346442518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * (2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 : Int) = (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 1 * 5896490311300190334181889352836417318961381254941840130229349118231833213768901193785799355951448625371055341876123504752054256197015564264760891346442518528 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2)))) = N3.frac (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203) (2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G023082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G023082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G023082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G023082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1193268108103 : Int) * 549755813888 - (596634054051 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1193268108102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (596634054051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1193268108102 : Int) = (1 : Int) * 1099511627776 * (596634054051 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) / q11EdgeS002G023082F03LogDown) = N3.frac (1) (1193268108102) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1274295560118540844627120728800551755999527944109807240083157010335798064902269238100880151027539296716424381999611669613152148106034888 : Int) * 2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 - (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635) * (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) = (39806935004712647153603047699859451184968035852675189230396404067118688424952953129183325413403521387101537557942753808996328193662199110258907299870730158433 : Int) * 15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 * 2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) = N3.frac (39806935004712647153603047699859451184968035852675189230396404067118688424952953129183325413403521387101537557942753808996328193662199110258907299870730158433) (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G023082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((39806935004712647153603047699859451184968035852675189230396404067118688424952953129183325413403521387101537557942753808996328193662199110258907299870730158433 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560) * (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Int) = (32916076359298260188508364640175266509891207526410361565930491376667039198093471340452217737747199150824411774469430982827490891672890086746775770381343192600264315376059677 : Int) * 486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogK : Rat) * L2.lo)) = N3.frac (32916076359298260188508364640175266509891207526410361565930491376667039198093471340452217737747199150824411774469430982827490891672890086746775770381343192600264315376059677) (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1274295560118540844627120728800551755999527944109807240083157010335798064902269238100880151027539296716424381999611669613152148106034888 : Int) * 2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 + (5279914566773386414459939940674122373571741537707471438532617713450474461263851118607489578540855970338800893022995118567710305994900585203 : Int) * 15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635) * (69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080 : Int) = (5686705000673235556567836390725281136678316610733653215581587358654894734388114081119985375782055789653299782346460574400088984464369748229044039741131896489 : Int) * 15572522536695873989124342712809112900919014466241883447625165598955606197920415917116839734847496352125977053671935909967492344369859635 * 2948245155650095167090944676418208659480690627470920065114674559115916606884450596892899677975724312685527670938061752376027128098507782132380445673221259264 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) = N3.frac (5686705000673235556567836390725281136678316610733653215581587358654894734388114081119985375782055789653299782346460574400088984464369748229044039741131896489) (69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1193268108102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((5686705000673235556567836390725281136678316610733653215581587358654894734388114081119985375782055789653299782346460574400088984464369748229044039741131896489 : Int) * 1193268108102 + (1 : Int) * 69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080) * (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) = (39806935005120319600805829142278041399058378927784525532931285440842511156650351819655047890739439964659838641788182475764843242923385982622425485718196780703 : Int) * 69494350097466528938572267372714918402044850504671687249131614607732320019419192641046920980856358799016009386397169877434925162321969150263253362297358254080 * 1193268108102 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) / q11EdgeS002G023082F03LogDown)) = N3.frac (39806935005120319600805829142278041399058378927784525532931285440842511156650351819655047890739439964659838641788182475764843242923385982622425485718196780703) (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G023082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((39806935005120319600805829142278041399058378927784525532931285440842511156650351819655047890739439964659838641788182475764843242923385982622425485718196780703 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560) * (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Int) = (32916076359306035923402832636693018560804834625126226862229595135314716272247695835419532528053587821173436419667783819908142658979887153589307748350107221960639030564666083 : Int) * 486460450682265702570005871609004428814313953532701810743921302254126240135934348487328446865994511593112065704780189142044476136253784051842773536081507778560 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) / q11EdgeS002G023082F03LogDown)) + ((q11EdgeS002G023082F03LogK : Rat) * L2.hi)) = N3.frac (32916076359306035923402832636693018560804834625126226862229595135314716272247695835419532528053587821173436419667783819908142658979887153589307748350107221960639030564666083) (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3900589680897 : Int) * 9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 ≤ (32916076359298260188508364640175266509891207526410361565930491376667039198093471340452217737747199150824411774469430982827490891672890086746775770381343192600264315376059677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 976817182056087620849019972417953228750531853889234504201413488175889271692026571150006762357073471819167708726711438700400888726314566691690753676809086977601039186788352 rfl
  have hInt114 : (32916076359298260188508364640175266509891207526410361565930491376667039198093471340452217737747199150824411774469430982827490891672890086746775770381343192600264315376059677 : Int) * 1099511627776 < ((3900589680897 : Int)+1) * 9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8301679573205633085518584695417366839881860143118170028115200705819133313908527866245631643747863349033342089414390191358736000469199808076428553575722113022398960813211647 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogK : Rat) * L2.lo))) = N3.frac (3900589680897) 1099511627776 := root129_rdn_cert (3900589680897 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3900589680899 : Int)-1) * 9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 < (32916076359306035923402832636693018560804834625126226862229595135314716272247695835419532528053587821173436419667783819908142658979887153589307748350107221960639030564666083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247831357765517343252472484987192449463431107057952212512055578689299614535277139331881063832490346948448203120766275368788878020611957692279451286537097314621349227921407 rfl
  have hInt118 : (32916076359306035923402832636693018560804834625126226862229595135314716272247695835419532528053587821173436419667783819908142658979887153589307748350107221960639030564666083 : Int) * 1099511627776 ≤ (3900589680899 : Int) * 9278496755261720706367604667835320068632391997007404532316614193995022585600554437395638406104936820852509798141101630059136889195514374768119307252531200000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9030665397496203363115132182848127619168960889949452319804558615305722971065277298063757342272446473904061595020335354690348011174902417075839855965994102685378650772078592 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) / q11EdgeS002G023082F03LogDown)) + ((q11EdgeS002G023082F03LogK : Rat) * L2.hi))) = N3.frac (3900589680899) 1099511627776 := root129_rup_cert (3900589680899 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G023082F03LogPositive.lo = N3.frac (3900589680897) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G023082F03LogPositive.hi = N3.frac (3900589680899) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3900589680897 : Int) * 1099511627776 = (3900589680897 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogK : Rat) * L2.lo))) = q11EdgeS002G023082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3900589680899 : Int) * 1099511627776 = (3900589680899 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G023082F03LogY * q11EdgeS002G023082F03LogP6) / ((1 : Rat) - (q11EdgeS002G023082F03LogY ^ 2))))) + ((q11EdgeS002G023082F03LogUp - q11EdgeS002G023082F03LogDown) / q11EdgeS002G023082F03LogDown)) + ((q11EdgeS002G023082F03LogK : Rat) * L2.hi))) = q11EdgeS002G023082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G023082F03LogValue : QI := ⟨((3900589680897 : Rat) / 1099511627776), ((3900589680899 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G023082F03LogValue_exact : logI q11EdgeS002G023082F03LogArgument = q11EdgeS002G023082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082F03LogArgument q11EdgeS002G023082F03LogK q11EdgeS002G023082F03LogPositive q11EdgeS002G023082F03LogValue q11EdgeS002G023082F03LogK_exact q11EdgeS002G023082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03LogArgument = N3.frac (879240278874509695660387198940257993755852681) (25317416714321952595474113293215092025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25317416714321952595474113293215092025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25317416714321952595474113293215092024999999 rfl
  have hInt7 : (0 : Int) * 25317416714321952595474113293215092025000000 < (879240278874509695660387198940257993755852681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 879240278874509695660387198940257993755852680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F03LogPositive.lo = N3.frac (3900589680897) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082F03LogPositive.hi = N3.frac (3900589680899) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G023082F03LogValue.lo = N3.frac (3900589680897) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082F03LogValue.hi = N3.frac (3900589680899) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3900589680897 : Int) * 1099511627776 = (3900589680897 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082F03LogPositive.lo = q11EdgeS002G023082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3900589680899 : Int) * 1099511627776 = (3900589680899 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G023082F03LogPositive.hi = q11EdgeS002G023082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082F03AtanMagnitude : Rat := ((9879330957685422691903 : Rat) / 303618424850000000000)
def q11EdgeS002G023082F03AtanReduced : Rat := ((303618424850000000000 : Rat) / 9879330957685422691903)
def q11EdgeS002G023082F03AtanRatio : Rat := ((303618424850000000000 : Rat) / 9879330957685422691903)
def q11EdgeS002G023082F03AtanDown : Rat := ((16895475511 : Rat) / 549755813888)
def q11EdgeS002G023082F03AtanUp : Rat := ((33790951023 : Rat) / 1099511627776)
def q11EdgeS002G023082F03AtanIndex : Nat := 0
theorem q11EdgeS002G023082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082F03AtanArgument = q11EdgeS002G023082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082F03AtanArgument = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (0 : Int) * 303618424850000000000 ≤ (9879330957685422691903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9879330957685422691903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082F03AtanMagnitude = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9879330957685422691903 : Int) * 303618424850000000000 = (9879330957685422691903 : Int) * 303618424850000000000 := rfl
  have hBridge11 : q11EdgeS002G023082F03AtanArgument = q11EdgeS002G023082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082F03AtanMagnitude = q11EdgeS002G023082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G023082F03AtanMagnitude = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt5 : (1 : Int) * 303618424850000000000 < (9879330957685422691903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9575712532835422691902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (303618424850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 303618424850000000000 * (9879330957685422691903 : Int) = (303618424850000000000 : Int) * 1 * (9879330957685422691903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082F03AtanMagnitude) = N3.frac (303618424850000000000) (9879330957685422691903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082F03AtanReduced = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hInt14 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (303618424850000000000 : Int) * 9879330957685422691903 = (303618424850000000000 : Int) * 9879330957685422691903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082F03AtanMagnitude) = q11EdgeS002G023082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082F03AtanIndex_exact : atIdx q11EdgeS002G023082F03AtanReduced = q11EdgeS002G023082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G023082F03AtanReduced = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9879330957685422691903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9879330957685422691902 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (303618424850000000000 : Int) * 8 < (1 : Int) * 9879330957685422691903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7450383558885422691902 rfl
  have hBridge13 : q11EdgeS002G023082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082F03AtanIndex]
theorem q11EdgeS002G023082F03AtanRatio_exact : (q11EdgeS002G023082F03AtanReduced - (q11EdgeS002G023082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082F03AtanReduced * ((q11EdgeS002G023082F03AtanIndex : Rat) / 4)) = q11EdgeS002G023082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G023082F03AtanReduced = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((303618424850000000000 : Int) * 1 - (0 : Int) * 9879330957685422691903) * (9879330957685422691903 : Int) = (303618424850000000000 : Int) * 9879330957685422691903 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082F03AtanReduced - ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (303618424850000000000) (9879330957685422691903) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (303618424850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9879330957685422691903 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082F03AtanReduced * ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082F03AtanReduced * ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (303618424850000000000 : Int) * 1 * (9879330957685422691903 : Int) = (303618424850000000000 : Int) * 9879330957685422691903 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F03AtanReduced - ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F03AtanReduced * ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (303618424850000000000) (9879330957685422691903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082F03AtanRatio = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hInt35 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9879330957685422691903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (303618424850000000000 : Int) * 9879330957685422691903 = (303618424850000000000 : Int) * 9879330957685422691903 := rfl
  have hBridge38 : ((q11EdgeS002G023082F03AtanReduced - ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082F03AtanReduced * ((q11EdgeS002G023082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082F03AtanDown_exact : rdn q11EdgeS002G023082F03AtanRatio = q11EdgeS002G023082F03AtanDown := by
  have hBridge1 : q11EdgeS002G023082F03AtanRatio = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hInt2 : 0 < (9879330957685422691903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33790951022 : Int) * 9879330957685422691903 ≤ (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8332155968138331025134 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 < ((33790951022 : Int)+1) * 9879330957685422691903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1547174989547091666768 rfl
  have hBridge5 : (rdn q11EdgeS002G023082F03AtanRatio) = N3.frac (33790951022) 1099511627776 := root129_rdn_cert (33790951022 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33790951022 : Int) * 549755813888 = (16895475511 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082F03AtanRatio) = q11EdgeS002G023082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082F03AtanUp_exact : rup q11EdgeS002G023082F03AtanRatio = q11EdgeS002G023082F03AtanUp := by
  have hBridge1 : q11EdgeS002G023082F03AtanRatio = N3.frac (303618424850000000000) (9879330957685422691903) := rfl
  have hInt2 : 0 < (9879330957685422691903 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33790951023 : Int)-1) * 9879330957685422691903 < (303618424850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8332155968138331025133 rfl
  have hInt4 : (303618424850000000000 : Int) * 1099511627776 ≤ (33790951023 : Int) * 9879330957685422691903 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1547174989547091666769 rfl
  have hBridge5 : (rup q11EdgeS002G023082F03AtanRatio) = N3.frac (33790951023) 1099511627776 := root129_rup_cert (33790951023 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082F03AtanUp = N3.frac (33790951023) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33790951023 : Int) * 1099511627776 = (33790951023 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082F03AtanRatio) = q11EdgeS002G023082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082F03AtanH0 : Rat := ((8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS002G023082F03AtanH1 : Rat := ((9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS002G023082F03AtanH2 : Rat := ((19118743346075050782315061894361884875575238675310411771779722794082896117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS002G023082F03AtanH3 : Rat := ((9036403407928503711621747928013690585587207709599 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G023082F03AtanH4 : Rat := ((3321976890105545024041895 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G023082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082F03AtanP1 : Rat := ((285457092742800711121 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082F03AtanP2 : Rat := ((81485751797171926416018336705863293076641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082F03AtanP3 : Rat := ((23260685807982146319923187313248500381692543695511770754024561 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082F03AtanP4 : Rat := ((6639927745950307835735065458322026698696715029511784917824007091751986283499842881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082F03AtanP5 : Rat := ((1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082F03AtanP6 : Rat := ((541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082F03AtanH6_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 6 0 = q11EdgeS002G023082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082F03AtanH5_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 5 1 = q11EdgeS002G023082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-285457092742800711121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH6)) = q11EdgeS002G023082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 5 0 q11EdgeS002G023082F03AtanH6 q11EdgeS002G023082F03AtanH5 q11EdgeS002G023082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5418d6eefea07eaf : q11EdgeS002G023082F03AtanH4 = N3.frac (3321976890105545024041895) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanH4_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 4 2 = q11EdgeS002G023082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH4 = N3.frac (3321976890105545024041895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5418d6eefea07eaf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-285457092742800711121 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-285457092742800711121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH5) = N3.frac (-285457092742800711121) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-285457092742800711121 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3321976890105545024041895 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH5)) = N3.frac (3321976890105545024041895) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3321976890105545024041895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3321976890105545024041895 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH5)) = q11EdgeS002G023082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 4 1 q11EdgeS002G023082F03AtanH5 q11EdgeS002G023082F03AtanH4 q11EdgeS002G023082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8b8a37746151a4f1 : q11EdgeS002G023082F03AtanH3 = N3.frac (9036403407928503711621747928013690585587207709599) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanH3_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 3 3 = q11EdgeS002G023082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH3 = N3.frac (9036403407928503711621747928013690585587207709599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b8a37746151a4f1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH4 = N3.frac (3321976890105545024041895) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5418d6eefea07eaf
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-285457092742800711121 : Int) * (3321976890105545024041895 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-948281865208299251935996345472942647696414295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH4) = N3.frac (-948281865208299251935996345472942647696414295) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-948281865208299251935996345472942647696414295 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036403407928503711621747928013690585587207709599 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH4)) = N3.frac (9036403407928503711621747928013690585587207709599) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036403407928503711621747928013690585587207709599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036403407928503711621747928013690585587207709599 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH4)) = q11EdgeS002G023082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 3 2 q11EdgeS002G023082F03AtanH4 q11EdgeS002G023082F03AtanH3 q11EdgeS002G023082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f209282ec1257c11 : q11EdgeS002G023082F03AtanH2 = N3.frac (19118743346075050782315061894361884875575238675310411771779722794082896117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanH2_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 2 4 = q11EdgeS002G023082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH2 = N3.frac (19118743346075050782315061894361884875575238675310411771779722794082896117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f209282ec1257c11
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH3 = N3.frac (9036403407928503711621747928013690585587207709599) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8b8a37746151a4f1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-285457092742800711121 : Int) * (9036403407928503711621747928013690585587207709599 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2579505445678407290816271174005935723847079109179951826158870857750479 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH3) = N3.frac (-2579505445678407290816271174005935723847079109179951826158870857750479) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2579505445678407290816271174005935723847079109179951826158870857750479 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19118743346075050782315061894361884875575238675310411771779722794082896117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH3)) = N3.frac (19118743346075050782315061894361884875575238675310411771779722794082896117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19118743346075050782315061894361884875575238675310411771779722794082896117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19118743346075050782315061894361884875575238675310411771779722794082896117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH3)) = q11EdgeS002G023082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 2 3 q11EdgeS002G023082F03AtanH3 q11EdgeS002G023082F03AtanH2 q11EdgeS002G023082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a831f415d2ffc48d : q11EdgeS002G023082F03AtanH1 = N3.frac (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanH1_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 1 5 = q11EdgeS002G023082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH1 = N3.frac (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a831f415d2ffc48d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH2 = N3.frac (19118743346075050782315061894361884875575238675310411771779722794082896117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f209282ec1257c11
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-285457092742800711121 : Int) * (19118743346075050782315061894361884875575238675310411771779722794082896117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5457580892466349763276417321504370198021626925555264233654683222858325983709940050730769617157 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH2) = N3.frac (-5457580892466349763276417321504370198021626925555264233654683222858325983709940050730769617157) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5457580892466349763276417321504370198021626925555264233654683222858325983709940050730769617157 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH2)) = N3.frac (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH2)) = q11EdgeS002G023082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 1 4 q11EdgeS002G023082F03AtanH2 q11EdgeS002G023082F03AtanH1 q11EdgeS002G023082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5d50492adcd77f15 : q11EdgeS002G023082F03AtanH0 = N3.frac (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanH0_exact : hsum (-q11EdgeS002G023082F03AtanDown ^ 2) 0 6 = q11EdgeS002G023082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge8 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (-285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082F03AtanH0 = N3.frac (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d50492adcd77f15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082F03AtanH1 = N3.frac (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a831f415d2ffc48d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-285457092742800711121 : Int) * (9631515178828827186042387921060654584357149167300749225175849445818797077440664416498180208553723 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2749384321656633298304961362408603126679855528542132447351220695969956097293747096113169380883268076869629531332053483 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH1) = N3.frac (-2749384321656633298304961362408603126679855528542132447351220695969956097293747096113169380883268076869629531332053483) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2749384321656633298304961362408603126679855528542132447351220695969956097293747096113169380883268076869629531332053483 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH1)) = N3.frac (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082F03AtanDown ^ 2)) * q11EdgeS002G023082F03AtanH1)) = q11EdgeS002G023082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082F03AtanDown ^ 2) 0 5 q11EdgeS002G023082F03AtanH1 q11EdgeS002G023082F03AtanH0 q11EdgeS002G023082F03AtanH1_exact hBridge33
theorem q11EdgeS002G023082F03AtanP0_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a2f76a5a18a86e9 : q11EdgeS002G023082F03AtanP1 = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP1_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP1 = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1a2f76a5a18a86e9
  have hBridge2 : q11EdgeS002G023082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP0 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (285457092742800711121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (285457092742800711121 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP0 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 0 q11EdgeS002G023082F03AtanP0 q11EdgeS002G023082F03AtanP1 q11EdgeS002G023082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4dedda08eee037da : q11EdgeS002G023082F03AtanP2 = N3.frac (81485751797171926416018336705863293076641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP2_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP2 = N3.frac (81485751797171926416018336705863293076641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dedda08eee037da
  have hBridge2 : q11EdgeS002G023082F03AtanP1 = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_1a2f76a5a18a86e9
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (285457092742800711121 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (81485751797171926416018336705863293076641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP1 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (81485751797171926416018336705863293076641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (81485751797171926416018336705863293076641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (81485751797171926416018336705863293076641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP1 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 1 q11EdgeS002G023082F03AtanP1 q11EdgeS002G023082F03AtanP2 q11EdgeS002G023082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7836dbc9f111354c : q11EdgeS002G023082F03AtanP3 = N3.frac (23260685807982146319923187313248500381692543695511770754024561) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP3_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP3 = N3.frac (23260685807982146319923187313248500381692543695511770754024561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7836dbc9f111354c
  have hBridge2 : q11EdgeS002G023082F03AtanP2 = N3.frac (81485751797171926416018336705863293076641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4dedda08eee037da
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (81485751797171926416018336705863293076641 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (23260685807982146319923187313248500381692543695511770754024561 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP2 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (23260685807982146319923187313248500381692543695511770754024561) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23260685807982146319923187313248500381692543695511770754024561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (23260685807982146319923187313248500381692543695511770754024561 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP2 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 2 q11EdgeS002G023082F03AtanP2 q11EdgeS002G023082F03AtanP3 q11EdgeS002G023082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_456f97a6bba8fe91 : q11EdgeS002G023082F03AtanP4 = N3.frac (6639927745950307835735065458322026698696715029511784917824007091751986283499842881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP4_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP4 = N3.frac (6639927745950307835735065458322026698696715029511784917824007091751986283499842881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_456f97a6bba8fe91
  have hBridge2 : q11EdgeS002G023082F03AtanP3 = N3.frac (23260685807982146319923187313248500381692543695511770754024561) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7836dbc9f111354c
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23260685807982146319923187313248500381692543695511770754024561 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (6639927745950307835735065458322026698696715029511784917824007091751986283499842881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP3 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (6639927745950307835735065458322026698696715029511784917824007091751986283499842881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6639927745950307835735065458322026698696715029511784917824007091751986283499842881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (6639927745950307835735065458322026698696715029511784917824007091751986283499842881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP3 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 3 q11EdgeS002G023082F03AtanP3 q11EdgeS002G023082F03AtanP4 q11EdgeS002G023082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a260e96012069382 : q11EdgeS002G023082F03AtanP5 = N3.frac (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP5_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP5 = N3.frac (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a260e96012069382
  have hBridge2 : q11EdgeS002G023082F03AtanP4 = N3.frac (6639927745950307835735065458322026698696715029511784917824007091751986283499842881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_456f97a6bba8fe91
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6639927745950307835735065458322026698696715029511784917824007091751986283499842881 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP4 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP4 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 4 q11EdgeS002G023082F03AtanP4 q11EdgeS002G023082F03AtanP5 q11EdgeS002G023082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ea3a28fa4dfc703 : q11EdgeS002G023082F03AtanP6 = N3.frac (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanP6_exact : (q11EdgeS002G023082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G023082F03AtanP6 = N3.frac (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ea3a28fa4dfc703
  have hBridge2 : q11EdgeS002G023082F03AtanP5 = N3.frac (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a260e96012069382
  have hBridge3 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16895475511 : Int) * (16895475511 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (285457092742800711121 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082F03AtanDown ^ 2) = (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanDown) := pow_two q11EdgeS002G023082F03AtanDown
  have hBridge10 : (q11EdgeS002G023082F03AtanDown ^ 2) = N3.frac (285457092742800711121) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1895414470381232702777692756475118019153409681486996230199542370608574205390875236415083252698569379601 : Int) * (285457092742800711121 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082F03AtanP5 * (q11EdgeS002G023082F03AtanDown ^ 2)) = N3.frac (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082F03AtanP5 * (q11EdgeS002G023082F03AtanDown ^ 2)) = q11EdgeS002G023082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082F03AtanDown ^ 2) 5 q11EdgeS002G023082F03AtanP5 q11EdgeS002G023082F03AtanP6 q11EdgeS002G023082F03AtanP5_exact hBridge19
def q11EdgeS002G023082F03AtanSeries : QI := ⟨((579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Rat) / (45045 * 2 ^ 507)), ((579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G023082F03AtanShifted : QI := ⟨((579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Rat) / (45045 * 2 ^ 507)), ((579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS002G023082F03AtanPositive : QI := ⟨((554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Rat) / (859165191650390625 * 2 ^ 507)), ((554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS002G023082F03AtanValue : QI := ⟨((1693328507629 : Rat) / 1099511627776), ((1693328507631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9d226775904949a0 : q11EdgeS002G023082F03AtanSeries.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6842b8674a7c1e3a : q11EdgeS002G023082F03AtanSeries.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanSeries_exact : atser q11EdgeS002G023082F03AtanRatio = q11EdgeS002G023082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082F03AtanRatio q11EdgeS002G023082F03AtanDown q11EdgeS002G023082F03AtanUp q11EdgeS002G023082F03AtanH0 q11EdgeS002G023082F03AtanP6 q11EdgeS002G023082F03AtanSeries
    q11EdgeS002G023082F03AtanDown_exact q11EdgeS002G023082F03AtanUp_exact q11EdgeS002G023082F03AtanH0_exact q11EdgeS002G023082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03AtanDown = N3.frac (16895475511) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082F03AtanUp = N3.frac (33790951023) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082F03AtanH0 = N3.frac (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5d50492adcd77f15
  have hBridge7 : q11EdgeS002G023082F03AtanP6 = N3.frac (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ea3a28fa4dfc703
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16895475511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16895475511 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16895475511 : Int) * (8735039509790783076816694971245439194287803125089875320636862324629561303949927678091114515302395624428408193599107462677 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (147582646125287620207869701722634167077529148785945258153863380329657285157559230655409516519988260032163724007665467087116600002947 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) = N3.frac (147582646125287620207869701722634167077529148785945258153863380329657285157559230655409516519988260032163724007665467087116600002947) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16895475511 : Int) * (541059504257662035178433740328702371589700971531477789488110853351176151553909017626101807626947602496060657718978591242721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) = N3.frac (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat)) = N3.frac (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((147582646125287620207869701722634167077529148785945258153863380329657285157559230655409516519988260032163724007665467087116600002947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) - ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat))) = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((147582646125287620207869701722634167077529148785945258153863380329657285157559230655409516519988260032163724007665467087116600002947 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (9141457604179129149471647775059724009601414904322991157936790148448108951626294403623870445153926241652355316461555908274671712505431 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (579853532140704616824396844150143915696864969811801136937904524905198142764127324866185227861189556152940505200320405992555944618454580543535921457073395599 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) + ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat))) = N3.frac (579853532140704616824396844150143915696864969811801136937904524905198142764127324866185227861189556152940505200320405992555944618454580543535921457073395599) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33790951023 : Int) * 549755813888 - (16895475511 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G023082F03AtanUp - q11EdgeS002G023082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((579853532140704616824396844150143915696864969811801136937904524905198142764127324866185227861189556152940505200320405992555944618454580543535921457073395599 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) + ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F03AtanUp - q11EdgeS002G023082F03AtanDown)) = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082F03AtanSeries.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d226775904949a0
  have hBridge52 : q11EdgeS002G023082F03AtanSeries.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6842b8674a7c1e3a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) - ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat))) = q11EdgeS002G023082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanH0) + ((q11EdgeS002G023082F03AtanDown * q11EdgeS002G023082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G023082F03AtanUp - q11EdgeS002G023082F03AtanDown)) = q11EdgeS002G023082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_284b9a49616254db : q11EdgeS002G023082F03AtanShifted.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c1561dff8c98d55f : q11EdgeS002G023082F03AtanShifted.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanShifted_exact : atanS q11EdgeS002G023082F03AtanReduced = q11EdgeS002G023082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082F03AtanReduced q11EdgeS002G023082F03AtanRatio q11EdgeS002G023082F03AtanIndex q11EdgeS002G023082F03AtanSeries q11EdgeS002G023082F03AtanShifted
    q11EdgeS002G023082F03AtanIndex_exact q11EdgeS002G023082F03AtanRatio_exact q11EdgeS002G023082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03AtanSeries.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9d226775904949a0
  have hBridge5 : q11EdgeS002G023082F03AtanSeries.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6842b8674a7c1e3a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082F03AtanSeries.lo) = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082F03AtanSeries.hi) = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082F03AtanShifted.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_284b9a49616254db
  have hBridge17 : q11EdgeS002G023082F03AtanShifted.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1561dff8c98d55f
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082F03AtanSeries.lo) = q11EdgeS002G023082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082F03AtanSeries.hi) = q11EdgeS002G023082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6263067fef87f58e : q11EdgeS002G023082F03AtanPositive.lo = N3.frac (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8cd3a90ff5b8fb7a : q11EdgeS002G023082F03AtanPositive.hi = N3.frac (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082F03AtanPositive_exact : atanP q11EdgeS002G023082F03AtanMagnitude = q11EdgeS002G023082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082F03AtanMagnitude q11EdgeS002G023082F03AtanReduced q11EdgeS002G023082F03AtanShifted q11EdgeS002G023082F03AtanPositive
    q11EdgeS002G023082F03AtanReduced_exact q11EdgeS002G023082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03AtanMagnitude = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (1 : Int) * 303618424850000000000 < (9879330957685422691903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9575712532835422691902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082F03AtanShifted.lo = N3.frac (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_284b9a49616254db
  have hBridge24 : q11EdgeS002G023082F03AtanShifted.hi = N3.frac (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c1561dff8c98d55f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (579853532157870042050102882976142944898040894646084047501423033876200428560797841220571988402976566457200148247304586182053474077478683822890601731929577359 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F03AtanShifted.hi) = N3.frac (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (579853532140704616761046542953182550691026450730637249551366719618239814039625369137439832826419335935827083015403697137905122275375998099192446489410758769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F03AtanShifted.lo) = N3.frac (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082F03AtanPositive.lo = N3.frac (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6263067fef87f58e
  have hBridge46 : q11EdgeS002G023082F03AtanPositive.hi = N3.frac (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cd3a90ff5b8fb7a
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082F03AtanShifted.hi) = q11EdgeS002G023082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082F03AtanShifted.lo) = q11EdgeS002G023082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082F03AtanValue_exact : atanI q11EdgeS002G023082F03AtanArgument = q11EdgeS002G023082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082F03AtanArgument q11EdgeS002G023082F03AtanMagnitude q11EdgeS002G023082F03AtanPositive q11EdgeS002G023082F03AtanValue
    q11EdgeS002G023082F03AtanMagnitude_exact q11EdgeS002G023082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03AtanArgument = N3.frac (9879330957685422691903) (303618424850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (303618424850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303618424849999999999 rfl
  have hInt7 : (0 : Int) * 303618424850000000000 ≤ (9879330957685422691903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9879330957685422691903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082F03AtanPositive.lo = N3.frac (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6263067fef87f58e
  have hBridge10 : q11EdgeS002G023082F03AtanPositive.hi = N3.frac (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8cd3a90ff5b8fb7a
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693328507629 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 200672600039980027589086799755435600207009324117824369399865978850888561059943643626920444455090013099930868646756408441758281620058205265107963968973905742201263275114496 rfl
  have hInt13 : (554403379064017601553255023206549970244820272582755698139094130406661024642860799295777199261720261448779033451651523106823728975505416837657970932020140669720853753226221 : Int) * 1099511627776 < ((1693328507629 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 159312458389418679771128361117609330973651420423215311855687877779703106076405392810376677880897176252758805880894820558754880784994059212643948934501294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS002G023082F03AtanPositive.lo) = N3.frac (1693328507629) 1099511627776 := root129_rdn_cert (1693328507629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693328507631 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 200672603347570923990919218715380437453596099542520647539131538726866897386124143761848281096996962406364737471538021244504868525062101095406617313494847210190240871350271 rfl
  have hInt17 : (554403379064345006059622215726307750109117198834116596889198642515939263334652875068552887005219031444071542188634744443375773535775331264438837129377868472174005407587347 : Int) * 1099511627776 ≤ (1693328507631 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 159312455081827783369295942157664493727064644998519033716422317903724769750224892675448841238990226946324937056113207756008293879990163382345295589980352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS002G023082F03AtanPositive.hi) = N3.frac (1693328507631) 1099511627776 := root129_rup_cert (1693328507631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082F03AtanValue.lo = N3.frac (1693328507629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G023082F03AtanValue.hi = N3.frac (1693328507631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693328507629 : Int) * 1099511627776 = (1693328507629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082F03AtanPositive.lo) = q11EdgeS002G023082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693328507631 : Int) * 1099511627776 = (1693328507631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082F03AtanPositive.hi) = q11EdgeS002G023082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082F03 : EV := ⟨⟨((2658961664543 : Rat) / 549755813888), ((2658961664547 : Rat) / 549755813888)⟩, ⟨((3900589680897 : Rat) / 2199023255552), ((3900589680899 : Rat) / 2199023255552)⟩, ⟨((1693328507629 : Rat) / 1099511627776), ((1693328507631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G023082F03AtU_exact : edge q11EdgeS002G023082F03U q11EdgeS002G023082Y = q11EdgeS002G023082F03 := by
  refine q11Edge082_exact q11EdgeS002G023082F03U q11EdgeS002G023082Y q11EdgeS002G023082F03LogArgument q11EdgeS002G023082F03AtanArgument q11EdgeS002G023082F03LogValue q11EdgeS002G023082F03AtanValue q11EdgeS002G023082F03
    q11EdgeS002G023082F03LogArgument_exact q11EdgeS002G023082F03AtanArgument_exact q11EdgeS002G023082F03LogValue_exact q11EdgeS002G023082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082F03U = N3.frac (29637992873056268075709) (5031641552646805205000) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (5031641552646805205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5031641552646805204999 rfl
  have hInt18 : (0 : Int) * 5031641552646805205000 ≤ (29637992873056268075709 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29637992873056268075709 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082F03LogValue.lo = N3.frac (3900589680897) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082F03LogValue.hi = N3.frac (3900589680899) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3900589680897 : Int) * (2199023255552 : Int) = (3900589680897 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) = N3.frac (3900589680897) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3900589680899 : Int) * (2199023255552 : Int) = (3900589680899 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) = N3.frac (3900589680899) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082F03AtanValue.lo = N3.frac (1693328507629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G023082F03AtanValue.hi = N3.frac (1693328507631) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3900589680897 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701566425345 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) - (1 : Rat)) = N3.frac (1701566425345) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29637992873056268075709 : Int) * (1701566425345 : Int) * (2212939357574419516862215749632000 : Int) = (10086202717481388086926040991288921 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) - (1 : Rat))) = N3.frac (10086202717481388086926040991288921) (2212939357574419516862215749632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (1693328507629 : Int) * (8644294365525076237743030272 : Int) = (2409964379249616507096796875 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.lo) = N3.frac (2409964379249616507096796875) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2212939357574419516862215749632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((10086202717481388086926040991288921 : Int) * 8644294365525076237743030272 + (2409964379249616507096796875 : Int) * 2212939357574419516862215749632000) * (2212939357574419516862215749632000 : Int) = (10703153598569289912742820991288921 : Int) * 2212939357574419516862215749632000 * 8644294365525076237743030272 := rfl
  have hBridge57 : ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.lo)) = N3.frac (10703153598569289912742820991288921) (2212939357574419516862215749632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3900589680899 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1701566425347 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) - (1 : Rat)) = N3.frac (1701566425347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29637992873056268075709 : Int) * (1701566425347 : Int) * (11064696787872097584311078748160000 : Int) = (50431013587466216420376317492596023 : Int) * 5031641552646805205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) - (1 : Rat))) = N3.frac (50431013587466216420376317492596023) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (1693328507631 : Int) * (8644294365525076237743030272 : Int) = (2409964379252462929829765625 : Int) * 1006328310529361041 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.hi) = N3.frac (2409964379252462929829765625) (8644294365525076237743030272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8644294365525076237743030272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11064696787872097584311078748160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50431013587466216420376317492596023 : Int) * 8644294365525076237743030272 + (2409964379252462929829765625 : Int) * 11064696787872097584311078748160000) * (11064696787872097584311078748160000 : Int) = (53515767992909368970558417492596023 : Int) * 11064696787872097584311078748160000 * 8644294365525076237743030272 := rfl
  have hBridge77 : ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.hi)) = N3.frac (53515767992909368970558417492596023) (11064696787872097584311078748160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2212939357574419516862215749632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5317923329086 : Int) * 2212939357574419516862215749632000 ≤ (10703153598569289912742820991288921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1880829578430020940876925628317696 rfl
  have hInt80 : (10703153598569289912742820991288921 : Int) * 1099511627776 < ((5317923329086 : Int)+1) * 2212939357574419516862215749632000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332109779144398575985290121314303 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.lo))) = N3.frac (5317923329086) 1099511627776 := root129_rdn_cert (5317923329086 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11064696787872097584311078748160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5317923329094 : Int)-1) * 11064696787872097584311078748160000 < (53515767992909368970558417492596023 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131889815135893645735528495054847 rfl
  have hInt84 : (53515767992909368970558417492596023 : Int) * 1099511627776 ≤ (5317923329094 : Int) * 11064696787872097584311078748160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9932806972736203938575550253105152 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.hi))) = N3.frac (5317923329094) 1099511627776 := root129_rup_cert (5317923329094 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082F03.g.lo = N3.frac (2658961664543) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5317923329086 : Int) * 549755813888 = (2658961664543 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.lo))) = q11EdgeS002G023082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082F03.g.hi = N3.frac (2658961664547) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5317923329094 : Int) * 549755813888 = (2658961664547 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082F03AtanValue.hi))) = q11EdgeS002G023082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082F03.l.lo = N3.frac (3900589680897) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3900589680897 : Int) * 2199023255552 = (3900589680897 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.lo) = q11EdgeS002G023082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082F03.l.hi = N3.frac (3900589680899) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3900589680899 : Int) * 2199023255552 = (3900589680899 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082F03LogValue.hi) = q11EdgeS002G023082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082F03.a.lo = N3.frac (1693328507629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1693328507629 : Int) * 1099511627776 = (1693328507629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G023082F03AtanValue.lo = q11EdgeS002G023082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082F03.a.hi = N3.frac (1693328507631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1693328507631 : Int) * 1099511627776 = (1693328507631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G023082F03AtanValue.hi = q11EdgeS002G023082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082F03_exact : edge (q11EdgeS002G023082X + frequencyEdge 3) q11EdgeS002G023082Y = q11EdgeS002G023082F03 := by
  rw [q11EdgeS002G023082F03U_exact]
  exact q11EdgeS002G023082F03AtU_exact

end Li2Lean.P0.Q11Data
end
